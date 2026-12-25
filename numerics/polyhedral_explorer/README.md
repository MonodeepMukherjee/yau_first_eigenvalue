Source of `visuals_polyhedral/explorer.html` (self-contained, works offline). Rebuild with

    npm install --no-save three esbuild
    npx esbuild main.js --bundle --minify --format=esm --outfile=bundle.js
    python3 -c "s=open('template.html').read(); b=open('bundle.js').read().replace('</script','<\\\\/script'); open('../../visuals_polyhedral/explorer.html','w').write(s.replace('/*BUNDLE*/',b))"

three.js is MIT licensed; its notice is kept in the bundle.
