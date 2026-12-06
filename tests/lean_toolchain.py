"""Check the pinned toolchain through the released executable and the official Elan bootstrap."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

PROGRAM = Path(sys.argv.pop(1)).resolve()
ELAN_INIT = Path(sys.argv.pop(1)).resolve()
DECISIONS = "1,0,3,ready 0,1,0,ready 0,0,2,run 0,0,0,exhausted"
NAME = "leanprover/lean4:v4.35.0"


class LeanSetup(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory(prefix="lean setup ")
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.bootstrap = self.root/"programs"
        self.bootstrap.mkdir()
        self.elan = self.root/"elan home"
        self.bin = self.elan/"bin"
        self.env = os.environ | {"ELAN_HOME": str(self.elan), "PATH": f"{self.bootstrap}:{os.environ['PATH']}"}
        self.toolchain = self.root/"lean-toolchain"
        self.toolchain.write_bytes((NAME+"\r\n").encode())
        self.output = self.root/"github path"
        self.log = self.root/"calls"
        self.write_program(self.bootstrap/"elan-init", """
echo "init $*" >> calls
if [ -e fail-init ]; then exit 8; fi
mkdir -p "$ELAN_HOME/bin"
cp programs/manager "$ELAN_HOME/bin/elan"
cp programs/lake "$ELAN_HOME/bin/lake"
""")
        self.write_program(self.bootstrap/"manager", """
echo "elan $*" >> calls
case "$1 $2" in
    "toolchain list") if [ -f available ]; then cat available; fi ;;
    "toolchain install") if [ -e fail-install ]; then exit 8; fi ;;
    default*) if [ -e fail-default ]; then exit 12; fi ;;
esac
""")
        self.write_program(self.bootstrap/"lake", """
echo "lake $*" >> calls
if [ -e fail-lake ]; then exit 11; fi
echo "Lake OK"
""")

    @staticmethod
    def write_program(p, body):
        p.write_text("#!/bin/sh\nset -eu\n"+body)
        p.chmod(0o755)

    def call(self, *args, code=0):
        result=subprocess.run([PROGRAM,*args],cwd=self.root,env=self.env,capture_output=True,text=True)
        self.assertEqual(result.returncode,code,result)
        return result

    def test_cold_then_warm(self):
        self.output.write_text("existing\n")
        args=[self.toolchain,"--github-path",self.output,"--attempts","1"]
        self.assertEqual(self.call(*args).stdout.strip(),"Lake OK")
        self.assertEqual(self.log.read_text().splitlines(),
                         ["init -y --default-toolchain none --no-modify-path","elan toolchain list",
                          "elan toolchain install "+NAME,"elan default "+NAME,"lake --version"])
        self.log.unlink()
        (self.root/"available").write_text(NAME+" (default)\n")
        self.call(*args)
        self.assertEqual(self.log.read_text().splitlines(),["elan toolchain list","elan default "+NAME,"lake --version"])
        self.assertEqual(self.output.read_text().splitlines(),["existing",str(self.bin),str(self.bin)])

    def test_toolchain_identity(self):
        (self.root/"available").write_text(NAME+"-rc1\n")
        self.call(self.toolchain)
        self.assertIn("elan toolchain install "+NAME,self.log.read_text().splitlines())

    def test_argument_rejection(self):
        for args in [[],[""],[self.toolchain,"--github-path",""],[self.toolchain,"--unknown","1"],
                     *([self.toolchain,"--attempts",n] for n in ["0","01","-1","not-a-count"])]:
            self.call(*args,code=64)
        self.assertFalse(self.log.exists())

    def test_missing_or_empty_toolchain(self):
        self.toolchain.unlink()
        for empty in [False,True]:
            if empty:self.toolchain.write_bytes(b"\r\n")
            self.call(self.toolchain,"--github-path",self.output,code=1)
            self.assertFalse(self.output.exists())
            self.assertFalse(self.log.exists())
        self.call(self.toolchain,code=1)
        self.assertEqual(self.log.read_text().splitlines(),["init -y --default-toolchain none --no-modify-path"])

    def test_process_failures(self):
        args=[self.toolchain,"--github-path",self.output,"--attempts","1"]
        for marker,code,last in [("fail-init",1,"init -y --default-toolchain none --no-modify-path"),
                                  ("fail-install",1,"elan toolchain install "+NAME),
                                  ("fail-default",12,"elan default "+NAME),("fail-lake",11,"lake --version")]:
            with self.subTest(marker=marker):
                flag=self.root/marker;flag.touch()
                self.call(*args,code=code)
                self.assertEqual(self.log.read_text().splitlines()[-1],last)
                self.assertEqual(self.output.exists(),marker!="fail-init")
                flag.unlink();self.log.unlink()

    def test_lake_proxy_missing_or_not_executable(self):
        self.call(self.toolchain)
        lake = self.bin/"lake"
        lake.unlink()
        self.call(self.toolchain, code=127)
        lake.touch(mode=0o644)
        self.call(self.toolchain, code=126)

    def test_official_bootstrap_and_linked_toolchain(self):
        # Elan installs its actual proxies in a private directory. A linked
        # toolchain keeps this manager test independent of a full Lean download.
        shutil.copyfile(ELAN_INIT,self.bootstrap/"elan-init")
        (self.bootstrap/"elan-init").chmod(0o755)
        subprocess.run([self.bootstrap/"elan-init","-y","--default-toolchain","none","--no-modify-path"],
                       cwd=self.root,env=self.env,check=True,capture_output=True)
        self.assertTrue((self.bin/"elan").is_file())
        linked=self.root/"linked"
        (linked/"bin").mkdir(parents=True)
        for name in ["lean","lake"]:
            self.write_program(linked/"bin"/name,'echo "linked toolchain"\n')
        subprocess.run([self.bin/"elan","toolchain","link","fixture",linked],cwd=self.root,env=self.env,check=True)
        self.toolchain.write_text("fixture\n")
        result=self.call(self.toolchain,"--github-path",self.output)
        self.assertIn("linked toolchain",result.stdout)
        self.assertEqual(self.output.read_text().splitlines(),[str(self.bin)])


if __name__ == "__main__":
    unittest.main()
