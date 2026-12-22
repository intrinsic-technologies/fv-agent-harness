# Running a C file

Pass the source path to the run tool. Each run starts a fresh TinyCC
process, which compiles one source file and links a native executable.
When compilation succeeds, the new program takes over that process.
Its return value from `main` becomes the exit status.

Use `int main(void)`. Standard input is closed. Include `<stdio.h>` for
`printf` or `puts`. The runtime supports only a subset of the C library.
Keep your source files outside `/work/.cc`, which holds compiler files.

## Testing a count

Try a small upper bound first. Check what happens when the bound itself
is prime. For example, there are two primes below 5, namely 2 and 3.
After checking the edge cases, restore the requested upper bound and run the
file again. Report the result from that run.
