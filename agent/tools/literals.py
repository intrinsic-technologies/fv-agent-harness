"""Assign stable linker sections to tools string constants in Clang assembly."""
import ast
import re
import sys

# The literal pool is part of the machine-code proofs. LLD's default
# string merging reorders unrelated constants when a path changes.
ORDER = (
    'chmod', 'EFAULT', '(empty directory)', ', size ',
    'EPERM', 'ENOENT', 'ENOSPC', ' is now 0',
    ' killed by signal ', 'ENOTDIR', 'EMFILE', 'EPIPE',
    'open', ' bytes (you are uid 2)', 'rename', 'write',
    'from', 'pipe2', '[pid ', 'ECHILD',
    'EIO', 'mode of ', '/work/examples.c', 'read',
    'to', 'EISDIR', 'ENOSYS', '/work/README.md',
    'getdents64', 'content', 'EBADF', 'E?',
    '/work/', 'wrote ', 'tools: non-text or oversized output', ' (operation not permitted by the kernel)',
    'mode must be octal', ']\n', '/work/bin/tinycc', 'ENOTEMPTY',
    ' -> ', 'wait4', 'path', ' bytes to ',
    ', owner uid ', '/work/notes.md', ' (permission denied by the kernel)', 'tinycc',
    'ENOMEM', 'mode must be between 0 and 0777', 'renamed ', 'EINVAL',
    ', mode 0', 'ENOEXEC', 'tools: invalid arguments or path denied', ' (no such file or directory)',
    ' exited with status ', 'stat', '\n[... truncated]', 'execve failed: ',
    'mode', 'EAGAIN', 'EACCES', '("',
    'directory', 'fork', 'work', 'EEXIST',
    '") failed: ', '(empty file)', 'regular file',
)


# Match local string objects only. Other data, including the compiler
# bytes and workspace contents, passes through unchanged.
LITERAL = re.compile(r'^\.L\.str(?:\.\d+)?:\n\s*\.asciz\s+("[^\n]+")$', re.M)


def assign(match):
    value = ast.literal_eval(match[1])
    if value not in ORDER:
        return match[0]
    return f'\t.pushsection .literal.{ORDER.index(value):02},"a",@progbits\n{match[0]}\n\t.popsection'


if __name__ == "__main__":
    sys.stdout.write(LITERAL.sub(assign, sys.stdin.read()))
