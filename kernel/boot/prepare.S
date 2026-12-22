/* uint64_t metal_prepare(uint32_t magic, uint32_t mbi)
 * Validate the Multiboot memory map and four source modules before moving
 * any data. Return the token file length, or UINT64_MAX on failure.
 *
 * The loader must already provide readable boot records and RAM for the
 * active page tables and stack. Boot preparation is verified at fixed PCs.
 * Padding between basic blocks keeps the independent checks and relocation
 * routines at their audited addresses. Jumps skip all .fill regions.
 *
 * Frame relative to RBP: eight source spans at -192, four lengths at -112,
 * parsed boot parameters at -248. The spans are the info block, memory map,
 * descriptors, command line, service, tools, token, and controller. */
	.text
	.globl	metal_prepare
	.p2align	4, 0x90
	.type	metal_prepare,@function
metal_prepare:
	movq	$-1, %rax
	cmpl	$0x2badb002, %edi
	jne	.Lreturn
	movl	$__bss_end, %ecx
	cmpq	$0x800000, %rcx
	ja	.Lreturn
	movl	%esi, %ecx
	andl	$3, %ecx
	jne	.Lreturn
	pushq	%rbp
	movq	%rsp, %rbp
	pushq	%r15
	pushq	%r14
	pushq	%r13
	pushq	%r12
	pushq	%rbx
	subq	$216, %rsp
	movl	%esi, %r15d
	leal	-0x3fffffcd(%rsi), %edx
	xorl	%ecx, %ecx
	cmpl	$-0x3fffefcd, %edx
	jae	.Lcheck_map
.Lread_info:
	testl	%ecx, %ecx
	je	.Lleave
	movl	(%r15), %ecx
	notl	%ecx
	testb	$76, %cl
	jne	.Lleave
	movl	44(%r15), %edx
	cmpl	$0x1000, %edx
	ja	.Lleave
	xorl	%ecx, %ecx
	testl	%edx, %edx
	je	.Lmap_validate
	movl	48(%r15), %esi
	leal	-0x40000000(%rsi), %edi
	cmpl	$-0x3ffff000, %edi
	jb	.Lmap_validate
	movl	$0x40000000, %edi
	subl	%esi, %edi
	cmpl	%edx, %edi
	jb	.Lmap_validate
	addl	%esi, %edx
	movl	%esi, -184(%rbp)
	movl	%edx, -180(%rbp)
	movl	$1, %ecx
	cmpl	$0x9e001, %edx
	jb	.Lmap_validate
	cmpl	$0x100000, %esi
	jb	.Lmap_bounds
	cmpl	$0x200001, %edx
	jb	.Lmap_validate
.Lmap_bounds:
	cmpq	$__bss_end, %rsi
	jb	.Lmap_extent
	cmpl	$0x1200001, %edx
	jb	.Lmap_validate
.Lmap_extent:
	xorl	%ecx, %ecx
	cmpl	$0x21a00000, %esi
	setae	%cl
.Lmap_validate:
	testl	%ecx, %ecx
	je	.Lleave
	movq	-192(%rbp), %r9
	movq	-184(%rbp), %r10
	movq	%r10, %rdx
	shrq	$32, %rdx
	movq	%r9, %r8
	shrq	$32, %r8
	xorl	%edi, %edi
	movl	%edx, %ecx
	subl	%r10d, %ecx
	jbe	.Lcheck_low
	movq	%r8, -80(%rbp)
	cmpl	$24, %ecx
	movq	%r9, -88(%rbp)
	movq	%r10, -72(%rbp)
	jae	.Lmap_start
	xorl	%ecx, %ecx
	movq	%rcx, -64(%rbp)
	movb	$1, %r9b
	movl	$0, -56(%rbp)
	movl	$0, -48(%rbp)
.Lmap_done:
	cmpl	$0, -48(%rbp)
	sete	%cl
	cmpl	$0, -56(%rbp)
	sete	%sil
	orb	%r9b, %cl
	orb	%sil, %cl
	movq	-64(%rbp), %rsi
	xorl	%edi, %edi
	movq	-88(%rbp), %r9
	movq	-80(%rbp), %r8
	movq	-72(%rbp), %r10
	jmp	.Lcheck_info
.Lcheck_map:
	leal	52(%rsi), %ecx
	movl	%esi, -192(%rbp)
	movl	%ecx, -188(%rbp)
	movl	$1, %ecx
	cmpl	$0x9dfcd, %esi
	jb	.Lread_info
	leal	-0x100000(%rsi), %edx
	cmpl	$0xfffcd, %edx
	jb	.Lread_info
	cmpl	$0x11fffcc, %esi
	ja	.Lcheck_high
	cmpq	$__bss_end, %r15
	jae	.Lread_info
.Lcheck_high:
	xorl	%ecx, %ecx
	cmpl	$0x21a00000, %esi
	setae	%cl
	jmp	.Lread_info
.Lcheck_low:
	movb	$1, %cl
	xorl	%esi, %esi
.Lcheck_info:
	testb	$1, %cl
	jne	.Lcheck_modules
	testl	$-0x100000, %r9d
	jne	.Lcheck_conventional
	cmpq	%rsi, %r8
	ja	.Lcheck_modules
.Lcheck_conventional:
	movl	$1, %edi
	cmpl	$0xfffff, %r10d
	ja	.Lcheck_modules
	xorl	%edi, %edi
	cmpq	%rsi, %rdx
	setbe	%dil
.Lcheck_modules:
	testl	%edi, %edi
	je	.Lleave

	/* Require exactly four descriptors, including the possibly empty token file. */
	movl	20(%r15), %r12d
	leal	-4(%r12), %ecx
	cmpl	$0, %ecx
	jne	.Lleave
	movl	24(%r15), %edi
	testb	$3, %dil
	jne	.Lleave
	movq	%rsi, %r14
	movl	%r12d, %esi
	shll	$4, %esi
	leaq	-176(%rbp), %rdx
	callq	safe_span
	testl	%eax, %eax
	je	.Lreject
	movl	16(%r15), %ebx
	leaq	-168(%rbp), %rdx
	movl	%ebx, %edi
	movl	$256, %esi
	callq	safe_span
	testl	%eax, %eax
	je	.Lreject
	xorl	%ecx, %ecx
	movq	$-1, %rax
	jmp	.Lmetadata_span
.Lnext_metadata:
	incq	%rcx
	cmpq	$2, %rcx
	je	.Lcommand_line
.Lmetadata_span:
	cmpl	$0xfffff, -176(%rbp,%rcx,8)
	ja	.Lnext_metadata
	movl	-172(%rbp,%rcx,8), %edx
	cmpq	%rdx, %r14
	jae	.Lnext_metadata
	jmp	.Lleave

	/* Check sorted, disjoint E820 records, required RAM extents and device exclusions. */
.Lmap_start:
	movl	%r10d, %esi
	movq	%rsi, -208(%rbp)
	movl	%r9d, %esi
	movq	%rsi, -200(%rbp)
	movb	$1, %r9b
	xorl	%ebx, %ebx
	movabsq	$0x100000001, %r8
	movabsq	$0x22fffd000001, %r13
	movl	%r10d, %esi
	movl	$0, -56(%rbp)
	movl	$0, -48(%rbp)
	xorl	%edi, %edi
	movq	%rdi, -64(%rbp)
	/* One 12-byte alignment NOP. The map proof counts this as one step. */
	.byte 0x66,0x66,0x66,0x2e,0x0f,0x1f,0x84,0,0,0,0,0
.Lmap_record:
	movl	%esi, %r11d
	movl	(%r11), %edi
	movl	$1, %r12d
	cmpl	$20, %edi
	jb	.Lmap_nonempty
	addl	$-4, %ecx
	cmpl	%ecx, %edi
	ja	.Lmap_nonempty
	movq	4(%r11), %r14
	movq	12(%r11), %rcx
	movq	%r14, %r10
	addq	%rcx, %r10
	jb	.Lmap_nonempty
	addl	%edi, %esi
	addl	$4, %esi
	testq	%rcx, %rcx
	je	.Lusable_memory
	cmpq	%rbx, %r14
	jae	.Lusable_low
	.p2align	4, 0x90
.Lmap_nonempty:
	movq	%rbx, %r10
.Lmap_advance:
	cmpl	$3, %r12d
	je	.Lmap_continue
	testl	%r12d, %r12d
	jne	.Lmap_done
.Lmap_continue:
	movl	%edx, %ecx
	subl	%esi, %ecx
	seta	%r9b
	cmpl	$24, %ecx
	jb	.Lmap_done
	movq	%r10, %rbx
	cmpl	%esi, %edx
	ja	.Lmap_record
	jmp	.Lmap_done
.Lusable_memory:
	movl	$3, %r12d
	movq	%rbx, %r10
	jmp	.Lmap_advance
.Lusable_low:
	cmpl	$1, 20(%r11)
	jne	.Luart_overlap
	testq	%r14, %r14
	movq	-64(%rbp), %rdi
	cmoveq	%rcx, %rdi
	movq	%rdi, -64(%rbp)
	cmpq	$0x40000000, %r10
	movl	-48(%rbp), %ecx
	movl	%ecx, %ebx
	cmovael	%r12d, %ebx
	cmpq	$0x100001, %r14
	cmovael	%ecx, %ebx
	movabsq	$0x3fffffffff, %rcx
	cmpq	%rcx, %r10
	movl	-56(%rbp), %edi
	movl	%edi, %ecx
	cmoval	%r12d, %ecx
	movq	%r8, %r11
	cmpq	%r8, %r14
	cmovael	%edi, %ecx
	leaq	-0x57e00002(%r8), %rdi
	cmpq	%rdi, %r14
	ja	.Lusable_high
	leaq	-0x58000000(%r11), %rdi
	cmpq	%rdi, %r10
	jae	.Ldevice_ranges
.Lusable_high:
	leaq	-0x159ff002(%r11), %rdi
	cmpq	%rdi, %r14
	ja	.Lreserved_map
	leaq	-0x15a00000(%r11), %rdi
	cmpq	%rdi, %r10
	jb	.Lreserved_map
.Ldevice_ranges:
	movl	%ecx, -56(%rbp)
	movl	%ebx, -48(%rbp)
	movq	%r11, %r8
	jmp	.Lmap_advance
.Luart_overlap:
	cmpq	$0x3fffffff, %r14
	ja	.Lreserved_memory
	cmpq	$0x100000, %r10
	ja	.Lmap_advance
.Lreserved_memory:
	movabsq	$0x3fffffffff, %rcx
	cmpq	%rcx, %r14
	ja	.Lreserved_low
	cmpq	%r8, %r10
	jae	.Lmap_advance
.Lreserved_low:
	cmpq	%rdx, %r14
	jae	.Lreserved_high
	cmpq	%r10, -208(%rbp)
	jb	.Lmap_advance
.Lreserved_high:
	cmpq	-80(%rbp), %r14
	jae	.Lreserved_info
	movl	-56(%rbp), %ecx
	movl	-48(%rbp), %ebx
	cmpq	%r10, -200(%rbp)
	jb	.Lmap_advance
	jmp	.Lreserved_next
.Lreserved_map:
	leaq	0xfffffe(%r13), %rdi
	cmpq	%rdi, %r14
	ja	.Lreserved_next
	cmpq	%r13, %r10
	jae	.Lrecord_done
	jmp	.Lreserved_next
.Lreserved_info:
	movl	-56(%rbp), %ecx
	movl	-48(%rbp), %ebx
.Lreserved_next:
	xorl	%r12d, %r12d
.Lrecord_done:
	movl	%ecx, -56(%rbp)
	movl	%ebx, -48(%rbp)
	jmp	.Lmap_advance

	/* Parse the bounded command line before any relocation can overwrite it. */
.Lcommand_line:
	movl	$256, %esi
	movq	%rbx, %rdi
	callq	kstrnlen
	movq	%rax, %r14
	movq	$-1, %rax
	cmpl	$256, %r14d
	je	.Lleave
	leaq	-248(%rbp), %rdi
	movq	%rbx, %rsi
	movl	%r14d, %edx
	callq	parse_params
	movl	%eax, %ecx
	movq	$-1, %rax
	testl	%ecx, %ecx
	je	.Lleave
	movl	-168(%rbp), %eax
	addl	%r14d, %eax
	incl	%eax
	movl	%eax, -164(%rbp)
	movl	24(%r15), %ecx
	jmp	.Llengths
	.fill	5, 1, 0x90
.Llengths:
	movq	$0, -104(%rbp)
	movq	$0, -112(%rbp)
	movq	%r12, %rax
	movq	%r12, -64(%rbp)
	testl	%r12d, %r12d
	je	.Ldisjoint
	movq	-64(%rbp), %rax
	leaq	(,%rax,8), %rdx
	xorl	%r12d, %r12d
	movl	$0x1000, %esi
	xorl	%r15d, %r15d
	movq	%rcx, -56(%rbp)
	movq	%rdx, -48(%rbp)
	jmp	.Lmodule_read
.Lmodule_next:
	incq	%r15
	addq	$8, %r12
	cmpq	%r12, %rdx
	je	.Ldisjoint

	/* Only the token file at index 2 may be empty. */
.Lmodule_read:
	movl	(%rcx,%r12,2), %ebx
	movl	4(%rcx,%r12,2), %r13d
	cmpl	%ebx, %r13d
	jne	.Lmodule_limit
	cmpl	$2, %r15d
	je	.Lempty_token
	jmp	.Lelf_limit
	.fill	4, 1, 0x90
.Lempty_token:
	movq	$0, -160(%rbp,%r12)
	movl	$7, %edi
	jmp	.Lmodule_status
.Lmodule_limit:
	movl	$0x800000, %eax
	cmpq	$16, %r12
	je	.Lcheck_length
.Lelf_limit:
	movl	$0x180000, %eax
	jmp	.Lcheck_length
	.fill	5, 1, 0x90
.Lcheck_length:
	movl	$1, %edi
	cmpl	$0x100000, %ebx
	jb	.Lmodule_status
	movl	%r13d, %r14d
	subl	%ebx, %r14d
	jbe	.Lmodule_status
	cmpl	%eax, %r14d
	ja	.Lmodule_status
	leaq	-160(%rbp), %rax
	leaq	(%rax,%r12), %rdx
	movl	%ebx, %edi
	movl	%r14d, %esi
	callq	safe_span
	testl	%eax, %eax
	je	.Linvalid_span
	cmpl	$0x803fff, %ebx
	movq	-56(%rbp), %rcx
	movq	-48(%rbp), %rdx
	movl	$0x1000, %esi
	movl	$1, %edi
	ja	.Lspan_valid
	cmpl	$0x803000, %r13d
	ja	.Lmodule_status
.Lspan_valid:
	jmp	.Lsave_length
	.fill	21, 1, 0x90
.Lsave_length:
	movl	%r14d, -112(%rbp,%r15,4)
	xorl	%edi, %edi
	jmp	.Lmodule_status
.Linvalid_span:
	movq	-56(%rbp), %rcx
	movq	-48(%rbp), %rdx
	movl	$0x1000, %esi
	movl	$1, %edi
.Lmodule_status:
	cmpl	$7, %edi
	je	.Lmodule_next
	testl	%edi, %edi
	je	.Lmodule_next
.Lreject:
	movq	$-1, %rax
.Lleave:
	addq	$216, %rsp
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
.Lreturn:
	retq

	/* Check all pairs of input intervals, then protect live sources during relocation. */
.Ldisjoint:
	movq	-64(%rbp), %rax
	addq	$4, %rax
	movl	%eax, %ecx
	movb	$1, %sil
	xorl	%edx, %edx
	jmp	.Linterval
.Lnext_interval:
	incq	%rdx
	cmpq	%rax, %rdx
	setb	%sil
	cmpq	%rcx, %rdx
	je	.Lprotect_tools
.Linterval:
	testq	%rdx, %rdx
	je	.Lnext_interval
	movl	-192(%rbp,%rdx,8), %edi
	movl	-188(%rbp,%rdx,8), %r8d
	xorl	%r9d, %r9d
	jmp	.Lprior
.Lnext_prior:
	incq	%r9
	cmpq	%r9, %rdx
	je	.Lnext_interval
.Lprior:
	cmpl	%r8d, -192(%rbp,%r9,8)
	jae	.Lnext_prior
	cmpl	-188(%rbp,%r9,8), %edi
	jae	.Lnext_prior
	movq	$-1, %rax
	testb	$1, %sil
	jne	.Lleave
.Lprotect_tools:
	movl	-112(%rbp), %r15d
	leal	0x900000(%r15), %ebx
	movl	-152(%rbp), %r14d
	movq	$-1, %rax
	cmpl	%ebx, %r14d
	jae	.Lprotect_controller
	cmpl	$0x900000, -148(%rbp)
	ja	.Lleave
.Lprotect_controller:
	movl	-136(%rbp), %edx
	movl	-132(%rbp), %ecx
	movq	%rdx, -56(%rbp)
	cmpl	%ebx, %edx
	jae	.Lprotect_controller_tail
	cmpl	$0x900000, %ecx
	ja	.Lleave
.Lprotect_controller_tail:
	movl	-108(%rbp), %eax
	movq	%rax, -88(%rbp)
	addl	$0xb00000, %eax
	movq	%rax, -48(%rbp)
	cmpl	$0xb00001, %ecx
	jb	.Linstall_token
	movq	-56(%rbp), %rax
	cmpl	-48(%rbp), %eax
	jb	.Lreject

	/* Copy into ramfs, zero the last page tail, and wipe the original token bytes. */
.Linstall_token:
	movl	-104(%rbp), %eax
	movq	%rax, -80(%rbp)
	testq	%rax, %rax
	je	.Lclear_scratch
	movq	boot_layout(%rip), %rax
	movq	%rax, %rcx
	shrq	$32, %rcx
	movabsq	$-0x800000000000, %r12
	addq	%rax, %r12
	testq	%rcx, %rcx
	cmoveq	%rax, %r12
	movl	-144(%rbp), %esi
	movq	%rsi, -72(%rbp)
	movq	%r12, %rdi
	movq	-80(%rbp), %r13
	movq	%r13, %rdx
	callq	memcpy
	addq	%r13, %r12
	movl	%r13d, %edx
	negl	%edx
	andl	$0xfff, %edx
	movq	%r12, %rdi
	xorl	%esi, %esi
	callq	memset
	movq	-72(%rbp), %rdi
	xorl	%esi, %esi
	movq	%r13, %rdx
	callq	memset
.Lclear_scratch:
	movl	$0x803000, %edi
	callq	kzero_page
	jmp	.Lrelocate
	.fill	47, 1, 0x90

	/* Relocate the three programs and clear holes in the low memory layout. */
.Lrelocate:
	movl	-160(%rbp), %esi
	movl	$0x900000, %edi
	movq	%r15, %rdx
	callq	memmove
	movl	$0xb00000, %edi
	movq	%r14, %rsi
	movq	-88(%rbp), %r13
	movq	%r13, %rdx
	callq	memmove
	movl	-100(%rbp), %r14d
	movl	$0xd00000, %edi
	movq	-56(%rbp), %rsi
	movq	%r14, %rdx
	callq	memmove
	movl	$__load_end, %eax
	movl	$0x803000, %edx
	subq	%rax, %rdx
	movl	$__load_end, %edi
	xorl	%esi, %esi
	callq	memset
	movl	$0x804000, %edi
	movl	$0xfc000, %edx
	xorl	%esi, %esi
	callq	memset
	movl	$0x200000, %r12d
	movl	$0x200000, %edx
	subl	%r15d, %edx
	movq	%rbx, %rdi
	xorl	%esi, %esi
	callq	memset
	subl	%r13d, %r12d
	movq	-48(%rbp), %r13
	movq	%r13, %rdi
	xorl	%esi, %esi
	movq	%r12, %rdx
	callq	memset
	leal	0xd00000(%r14), %r15d
	movl	$0x500000, %edx
	subl	%r14d, %edx
	movq	%r15, %rdi
	xorl	%esi, %esi
	callq	memset
	leaq	-248(%rbp), %rsi
	movl	$0x801000, %edi
	movl	$40, %edx
	callq	memcpy
	movl	$0x900000, 0x802000

	/* Descriptor 2 carries only the file length. Its bytes are already in ramfs. */
	movl	%ebx, 0x802004
	movl	$0, 0x802008
	movl	$0, 0x80200c
	movl	$0xb00000, 0x802010
	movl	%r13d, 0x802014
	movl	$0, 0x802018
	movl	$0, 0x80201c
	movl	$0, 0x802020
	movq	-80(%rbp), %rax
	movl	%eax, 0x802024
	movl	$0, 0x802028
	movl	$0, 0x80202c
	movl	$0xd00000, 0x802030
	movl	%r15d, 0x802034
	movl	$0, 0x802038
	movl	$0, 0x80203c
	jmp	.Lcanonical
	.fill	53, 1, 0x90
.Lcanonical:
	movl	$12, 0x800000
	movl	$0x801000, 0x800010
	movq	-64(%rbp), %rax
	movl	%eax, 0x800014
	movl	$0x802000, 0x800018
	callq	arch_pa_bits
	cmpl	$46, %eax
	jb	.Lhardware_failed
	callq	metal_pci_init
	movl	%eax, %ecx
	movq	-80(%rbp), %rax
	testl	%ecx, %ecx
	jne	.Lleave

	/* Clear all temporary Multiboot storage on late hardware failure. */
.Lhardware_failed:
	movl	$0x800000, %edi
	movl	$0x4000, %edx
	xorl	%esi, %esi
	callq	memset
	jmp	.Lreject
.Lprepare_end:
	.size	metal_prepare, .Lprepare_end-metal_prepare
	.section .note.GNU-stack,"",@progbits
