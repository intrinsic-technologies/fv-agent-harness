.section .text.start,"ax",@progbits
.globl _start
.type _start,@function
_start:
    cld
    movq (%rsp), %rdi           /* SysV initial stack: argc, argv[], NULL, envp[] */
    leaq 8(%rsp), %rsi
    andq $-16, %rsp
    call main
    movslq %eax, %rdi
    movl $25, %eax              /* SYS_EXIT_GROUP */
    syscall
    ud2
.size _start, .-_start
.section .note.GNU-stack,"",@progbits
