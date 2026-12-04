#:property PublishAot=false
using System.Diagnostics;
using System.Reflection.Metadata;
using System.Reflection.PortableExecutable;
using System.Security.Cryptography;

var root = Path.GetFullPath(args[0]);
var managed = Path.GetFullPath(args[1]);
var component = args[2];
var project = "tools/StrataLint." + component + "/";
var start = new ProcessStartInfo("git") { WorkingDirectory = root, RedirectStandardOutput = true };
foreach (var arg in new[] { "ls-files", "-z", "--", project + "*.cs" }) start.ArgumentList.Add(arg);
using var git = Process.Start(start) ?? throw new InvalidOperationException("cannot start git");
var expected = git.StandardOutput.ReadToEnd().Split('\0', StringSplitOptions.RemoveEmptyEntries)
    .ToHashSet(StringComparer.Ordinal);
git.WaitForExit();
if (git.ExitCode != 0 || expected.Count == 0) throw new InvalidDataException("missing registered project sources");

var assembly = Path.Combine(managed, "StrataLint." + component + ".dll");
var symbols = Path.Combine(managed, "StrataLint." + component + ".pdb");
using var binary = new PEReader(File.OpenRead(assembly));
using var pdb = MetadataReaderProvider.FromPortablePdbStream(File.OpenRead(symbols));
var metadata = pdb.GetMetadataReader();
var id = new BlobContentId(metadata.DebugMetadataHeader!.Id);
var codeViewEntry = binary.ReadDebugDirectory().Single(entry => entry.Type == DebugDirectoryEntryType.CodeView);
var codeView = binary.ReadCodeViewDebugDirectoryData(codeViewEntry);
if (codeView.Guid != id.Guid || codeViewEntry.Stamp != id.Stamp)
    throw new InvalidDataException("portable PDB does not belong to the selected assembly");

var sha256 = new Guid("8829d00f-11b8-4213-878b-770e8597ac16");
var mappedRoot = "/trureturing-tools/";
var seen = new HashSet<string>(StringComparer.Ordinal);
foreach (var handle in metadata.Documents)
{
    var document = metadata.GetDocument(handle);
    var name = metadata.GetString(document.Name).Replace('\\', '/');
    if (!name.StartsWith(mappedRoot + project, StringComparison.Ordinal)) continue;
    var relative = name[mappedRoot.Length..];
    if (relative.StartsWith(project + "obj/", StringComparison.Ordinal)) continue;
    if (!expected.Contains(relative) || !seen.Add(relative) || metadata.GetGuid(document.HashAlgorithm) != sha256)
        throw new InvalidDataException("unexpected compiled document: " + relative);
    var actual = SHA256.HashData(File.ReadAllBytes(Path.Combine(root, relative)));
    if (!actual.AsSpan().SequenceEqual(metadata.GetBlobBytes(document.Hash)))
        throw new InvalidDataException("compiled source digest mismatch: " + relative);
}
if (!seen.SetEquals(expected))
    throw new InvalidDataException("missing compiled documents: " + string.Join(", ", expected.Except(seen)));
Console.WriteLine($"Verified {seen.Count} {component} project documents against the pinned source and assembly.");
