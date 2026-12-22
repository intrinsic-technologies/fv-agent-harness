# Single c6i.metal ENA image. Use METAL_NET=/path/to/reserved.json for deployment.
CC      := clang
LD      := ld.lld
PYTHON  ?= python3

CFLAGS_D2 := -target x86_64-unknown-none-elf -O1 -ffreestanding -nostdlib -fno-pie \
             -mcmodel=small -mgeneral-regs-only -mno-red-zone -mno-mmx -mno-sse -mno-sse2 \
             -mno-avx -fno-vectorize -fno-slp-vectorize -fno-jump-tables -fno-stack-protector \
             -fno-asynchronous-unwind-tables -fno-builtin
CFLAGS  := $(CFLAGS_D2) -std=c11 -fno-common -Wall -Wextra -Werror
ASFLAGS := -target x86_64-unknown-none-elf -fno-pie -mcmodel=small -Wall -Werror
LDFLAGS := -nostdlib -static -no-pie -z max-page-size=4096 -z noexecstack -T linker.ld

LDFLAGS += --orphan-handling=error --fatal-warnings
B := build
IMAGE := $(B)/kernel-aws-metal.elf
METAL_NET ?= boot/synthetic.json
HEADERS := src/kernel.h $(wildcard arch/*.h include/*.h)
C_SRC := src/syscall.c src/proc.c src/file.c src/ramfs.c src/paging.c src/elf.c \
         src/eth_filter.c src/chacha20.c src/clock.c src/lib.c
ASM_SRC := boot/boot_handoff.S boot/prepare.S arch/trap.S arch/arch.S arch/ingress_filter.S arch/start_page.S
METAL_SRC := src/main.c src/nic_ena.c src/console.c boot/metal_entry.c src/pci.c boot/boot_cfg.c
OBJS := $(addprefix $(B)/,$(C_SRC:.c=.o) $(ASM_SRC:.S=.o) src/tx_budget.o src/next_limits.o \
          $(METAL_SRC:.c=.o))
TX_DEFS := $(if $(FV_MAX_TX_FRAMES),-DFV_MAX_TX_FRAMES=$(FV_MAX_TX_FRAMES)) \
           $(if $(FV_MAX_TX_BYTES),-DFV_MAX_TX_BYTES=$(FV_MAX_TX_BYTES))

.DELETE_ON_ERROR:
.PHONY: all ena gate artifacts clean FORCE
all ena: $(IMAGE)

$(B)/%.o: %.c $(HEADERS) Makefile
	@mkdir -p $(dir $@)
	$(CC) $(CFLAGS) -c $< -o $@
$(B)/%.o: %.S arch/kconst.h arch/nmi_tx_const.h Makefile
	@mkdir -p $(dir $@)
	$(CC) $(ASFLAGS) -c $< -o $@

# Re-evaluate network and quota inputs even for older replacement files.
$(B)/cfg/metal_net.h: boot/net_header.py $(METAL_NET) FORCE
	@mkdir -p $(dir $@)
	@$(PYTHON) boot/net_header.py "$(METAL_NET)" > $@.tmp
	@if cmp -s $@.tmp $@; then rm -f $@.tmp; else mv -f $@.tmp $@; fi
$(B)/boot/boot_cfg.o: $(B)/cfg/metal_net.h
$(B)/boot/boot_cfg.o: CFLAGS += -I$(B)/cfg
$(B)/.tx-defs: FORCE
	@mkdir -p $(B)
	@printf '%s\n' '$(strip $(TX_DEFS))' > $@.tmp
	@if cmp -s $@.tmp $@; then rm -f $@.tmp; else mv -f $@.tmp $@; fi
$(B)/src/next_limits.o: $(B)/.tx-defs
$(B)/src/next_limits.o: CFLAGS += $(TX_DEFS)

$(IMAGE): $(OBJS) linker.ld
	$(LD) $(LDFLAGS) -Map=$(B)/kernel.map -o $@ $(OBJS)

gate: $(IMAGE)
	$(PYTHON) gate_elf.py --mode ring0 $<

artifacts: gate
	$(PYTHON) ../scripts/gen-pinned-kernel.py --from $(B) --check

clean:
	rm -rf $(B)/arch $(B)/boot $(B)/cfg $(B)/src $(B)/test
	rm -f $(B)/.tx-defs $(B)/kernel.map $(IMAGE)

