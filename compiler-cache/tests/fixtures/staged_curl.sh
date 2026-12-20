#!/bin/sh
set -eu

# Only serve the read-only endpoints registered by this CLI fixture.
method=GET
include=no
while [ "$#" -gt 2 ]; do
    case "$1" in
        --include) include=yes ;;
        --request|-X) shift; method=$1 ;;
        --header|-H)
            shift
            if [ "$1" = '@-' ]; then /bin/cat >/dev/null; fi
            ;;
        --data*|--upload-file|--form*|-d|-T|-F|--url) exit 81 ;;
    esac
    shift
done
[ "$#" -eq 2 ] && [ "$1" = --url ] && [ "$include" = yes ] || exit 82
printf '%s %s\n' "$method" "$2" >> "$STAGED_HTTP_TRACE"
[ "$method" = GET ] || exit 83
case "$2" in
    "$STAGED_CATALOG_URL")
        reply=catalog
        if [ -f "$STAGED_FIXTURE/catalog-next.http" ]; then
            if [ -f "$STAGED_FIXTURE/catalog-seen" ]; then
                reply=catalog-next
            else
                : > "$STAGED_FIXTURE/catalog-seen"
            fi
        fi
        ;;
    "$STAGED_ASSET_URL") reply=asset ;;
    "$STAGED_API_URL") reply=api ;;
    *) exit 84 ;;
esac
exec /bin/cat "$STAGED_FIXTURE/$reply.http"
