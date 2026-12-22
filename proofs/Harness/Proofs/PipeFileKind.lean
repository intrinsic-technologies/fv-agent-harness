import Harness.Proofs.PipeDescriptorFields

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
variable {s t : Cpu} {root a x : BitVec 64} {m : Uart.Bus} {n : Nat}
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
variable {p q : Word} {r : KernelRun} {bs : List UInt8} {i : Nat}
open Device
variable {k : Nat} {v : BitVec n} {bus : Device.Bus}

open Pipes Loop
variable {u l : Nat} {w : Word} {mem mem' : Ram}
variable {d : Harness.Pipe} {wr : Bool} {entry depth : Nat} {ret : Word}
variable {addr asked : Word}

theorem writeDefaultCode : Slice 0x202786 [0x48,0xc7,0xc0,0xf7,0xff,0xff,0xff] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem writeDefault (o : Ordinary r) (h : Reached r k root 0x202786) :
    Changed r k root 0x20278d 0 0xfffffffffffffff7 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20278d
    (mov_r64_imm32_effect_step 0x202786 0x48 0xc0 (by decide) rfl rfl 0xfffffff7)
    (mov_r64_imm32_effect_exact 0x202786 0x48 0xc0 (by decide) rfl rfl 0xfffffff7)
    h.pc writeDefaultCode rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

structure Body (r : KernelRun) (k l : Nat) (root q ret : Word) (d : Harness.Pipe)
    (wr : Bool) (addr asked : Word) (j : BitVec 5) (val : Word) : Prop
    extends Path r k l root q ret d wr where
  proc : reg (stage r l) 7 = process d wr
  address : reg (stage r l) 2 = addr
  count : reg (stage r l) 1 = asked
  cap : reg (stage r l) 3 = num (amount asked)
  ref : reg (stage r l) j = val

theorem Selected.readType (s : Selected r k l root ret d false addr asked)
    (o : Ordinary r) : Body r k (l+7) root 0x2025a9 ret d false addr asked 12 (openAt d false) := by
  have file : reg (stage r l) 12 = openAt d false := s.file
  have a := loadField o s.dest 0 (.sib 12 none 0 (.d8 4)) (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
    (by change reg (stage r l) 12 + 4 = _; rw [file]) s.wire.kindBytes
  have val : reg (stage r (l+1)) 0 = 3 := a.val.trans (by rw [s.wire.kind]; rfl)
  obtain ⟨b,tb⟩ := cmpKind o a.dest 0xf8 1 rfl rfl (by constructor; decide; decide; kernel_rfl)
  change flags (stage r (l+2)) = cmpSpec (lo (stage r (l+1)) 0) 1 at tb
  have c := cond32 o b.dest 4 0xdb false (by rw [cc,tb,lo,val]; rfl) (by constructor; decide; decide; kernel_rfl) (by decide)
  obtain ⟨e,te⟩ := cmpKind o c.dest 0xf8 2 rfl rfl (by constructor; decide; decide; kernel_rfl)
  change flags (stage r (l+4)) = cmpSpec (lo (stage r (l+3)) 0) 2 at te
  have f := cond32 o e.dest 4 0xc9 false
    (by rw [cc,te,lo,c.regs,b.regs,val]; rfl) (by constructor; decide; decide; kernel_rfl) (by decide)
  obtain ⟨g,tg⟩ := cmpKind o f.dest 0xf8 3 rfl rfl (by constructor; decide; decide; kernel_rfl)
  change flags (stage r (l+6)) = cmpSpec (lo (stage r (l+5)) 0) 3 at tg
  have z := cond32 o g.dest 5 0xd6 false
    (by rw [cc,tg,lo,f.regs,e.regs,c.regs,b.regs,val]; rfl) (by constructor; decide; decide; kernel_rfl) (by decide)
  have kept (j : BitVec 5) (ne : j ≠ 0) :
      reg (stage r (l+7)) j = reg (stage r l) j := by
    rw [z.regs,g.regs,f.regs,e.regs,c.regs,b.regs,a.other _ ne]
  have steps := ((a.still.trans b.still).trans (c.still.trans e.still)).trans
    (f.still.trans (g.still.trans z.still))
  exact ⟨s.toPath.step steps z.dest (kept 4 (by decide)) (by intro eq; cases eq),
    (kept 7 (by decide)).trans s.proc,(kept 2 (by decide)).trans s.address,
    (kept 1 (by decide)).trans s.count,(kept 3 (by decide)).trans s.cap,
    (kept 12 (by decide)).trans file⟩

theorem Selected.writeType (s : Selected r k l root ret d true addr asked)
    (o : Ordinary r) : Body r k (l+6) root 0x20279b ret d true addr asked 14 (openAt d true) := by
  have file : reg (stage r l) 14 = openAt d true := s.file
  have a := loadField o s.dest 6 (.base 14 (.d8 4)) (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
    (by change reg (stage r l) 14 + 4 = _; rw [file]) s.wire.kindBytes
  have val : reg (stage r (l+1)) 6 = 4 := a.val.trans (by rw [s.wire.kind]; rfl)
  have b := writeDefault o a.dest
  obtain ⟨c,tc⟩ := cmpKind o b.dest 0xfe 1 rfl rfl (by constructor; decide; decide; kernel_rfl)
  change flags (stage r (l+3)) = cmpSpec (lo (stage r (l+2)) 6) 1 at tc
  have e := cond8 o c.dest 4 0x4f false
    (by rw [cc,tc,lo,b.other 6 (by decide),val]; rfl) (by constructor; decide; decide; kernel_rfl) (by decide)
  obtain ⟨f,tf⟩ := cmpKind o e.dest 0xfe 4 rfl rfl (by constructor; decide; decide; kernel_rfl)
  change flags (stage r (l+5)) = cmpSpec (lo (stage r (l+4)) 6) 4 at tf
  have z := cond32 o f.dest 5 0x11e false
    (by rw [cc,tf,lo,e.regs,c.regs,b.other 6 (by decide),val]; rfl) (by constructor; decide; decide; kernel_rfl) (by decide)
  have kept (j : BitVec 5) (n0 : j ≠ 0) (n6 : j ≠ 6) :
      reg (stage r (l+6)) j = reg (stage r l) j := by
    rw [z.regs,f.regs,e.regs,c.regs,b.other _ n0,a.other _ n6]
  have steps := (a.still.trans (b.still.trans c.still)).trans (e.still.trans (f.still.trans z.still))
  refine ⟨s.toPath.step steps z.dest (kept 4 (by decide) (by decide)) ?_,
    (kept 7 (by decide) (by decide)).trans s.proc,(kept 2 (by decide) (by decide)).trans s.address,
    (kept 1 (by decide) (by decide)).trans s.count,(kept 3 (by decide) (by decide)).trans s.cap,
    (kept 14 (by decide) (by decide)).trans file⟩
  intro _ j hj
  obtain ⟨h0,_,_,h6,_,_⟩ := upper_regs j hj
  exact kept j h0 h6

end JobChannel.HTTPS.Agent.Low
