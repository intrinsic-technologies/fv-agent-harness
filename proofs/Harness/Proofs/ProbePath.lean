import Harness.Proofs.ProbeLoop
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.PageTable Kernel.Spec.Elf
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
namespace Transfer
open Startup Startup.Window
open Pipes
variable {r : KernelRun} {k l n i : Nat} {root buf sp ret va e : Word}
variable {who : Fin 16} {mem mem' : Ram} {live : Present}
open HybridBytes
open _root_.JobChannel.Harness (chunkMax)
open JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart)
variable {p q : Word} {write : Bool}

theorem probeStart (o : Ordinary r) (h : Reached r k root 0x207d00)
    (ptr : reg (stage r k) 4 = sp) (room : Space (r.state k).cpu.external sp 1)
    (di : (reg (stage r k) 7).setWidth 32 = BitVec.ofNat 32 who.val)
    (si : reg (stage r k) 6 = buf) (dx : reg (stage r k) 2 = buf + num n)
    (cx : (reg (stage r k) 1).setWidth 32 = if write then 1 else 0)
    (row : Row who (r.state k).cpu.external)
    (lo : 2^32 ≤ buf.toNat) (hi : buf.toNat+n ≤ 0x104000000) (pos : 0 < n) :
    let l := k+28
    Pushed r k root 0x207d01 (sp-8) (reg (stage r k) 5) ∧
    LeafSteps r (k+1) l ∧ Reached r l root 0x207d80 ∧
    reg (stage r l) 7 = ptBase who ∧ reg (stage r l) 6 = pageStart buf ∧
    reg (stage r l) 2 = num (buf.toNat+n) ∧ (reg (stage r l) 1).setWidth 32 = needMask write ∧
    reg (stage r l) 8 = 0xffffffff00000000 ∧ reg (stage r l) 0 = 0 := by
  have store : Pushed r k root 0x207d01 (sp-8) (reg (stage r k) 5) :=
    push o h (by rw [ptr]) room.fst 0x55 (by unfold PushOpcode; decide) b207d00
  rw [BitVec.add_comm,endWord] at dx
  obtain ⟨a,h1,di1,si1,dx1,cx1,z⟩ := checkStart o store.dest (who := who) (write := write)
    (by rw [store.regs 7 (by decide),di]) ((store.regs 6 (by decide)).trans si)
    ((store.regs 2 (by decide)).trans dx) (by rw [store.regs 1 (by decide),cx])
  obtain ⟨b,h2,di2,si2,dx2,cx2,gt⟩ := checkCeiling o h1 di1 si1 dx1 cx1
    (z.trans (decide_eq_false (Nat.not_lt.mpr lo))) (by omega)
  have j := cond32 o h2 7 0x83 false (gt.trans (decide_eq_false (Nat.not_lt.mpr hi))) b207d20 (by decide)
  have before := (a.trans b).trans (retainedLeaf j)
  obtain ⟨c,h3,di3,si3,dx3,cx3⟩ := checkTable o j.dest (write := write)
    ((j.regs 7).trans di2) ((j.regs 6).trans si2) ((j.regs 2).trans dx2)
    (by rw [j.regs 1,cx2]) (row.move (store.over.trans (Over.plain before.still)).frame)
  obtain ⟨d,done⟩ := checkMask o h3 di3 si3 dx3 cx3 (by omega) (by omega)
  exact ⟨store,(before.trans c).trans d,done⟩

theorem check_leaves_base (o : Ordinary r) (h : Reached r k root 0x207d00)
    (ptr : reg (stage r k) 4 = sp) (top : Contains (r.state k).cpu.external sp ret)
    (room : Space (r.state k).cpu.external sp 1) (low : ret.toNat < 2^32)
    (di : (reg (stage r k) 7).setWidth 32 = BitVec.ofNat 32 who.val)
    (si : reg (stage r k) 6 = buf) (dx : reg (stage r k) 2 = buf + num n)
    (cx : (reg (stage r k) 1).setWidth 32 = if write then 1 else 0)
    (words : Row who (r.state k).cpu.external)
    (sparse : Sparse (homeOf who) live (r.state k).cpu.external)
    (span : Span live buf.toNat n) (pos : 0 < n) (cap : n ≤ chunkMax) :
    let l := k + (31+9*visits buf n)
    Back r k l root ret sp ∧ reg (stage r l) 0 = 0 ∧ Flow r k l (StackPart sp) := by
  obtain ⟨lower,upper⟩ := limitsOf span pos
  obtain ⟨store,s,pc,pt,start,last,mask,base,zero⟩ := probeStart o h ptr room di si dx cx
    words lower upper pos
  have body := checkWalk o pc start last base mask pt span pos cap
    (keptTables (s.still.high.trans store.high).ram sparse)
  have jump := jump32 o body.dest 0xdb b207da4 (by decide)
  have more : LeafSteps r (k+28) (k+28+9*visits buf n) :=
    ⟨body.still,fun j saved _ => body.kept j (by revert saved j; decide +kernel)⟩
  dsimp only
  rw [show k + (31+9*visits buf n) = k+28+9*visits buf n+1+2 by omega]
  exact leafBack o top low store ((s.trans more).trans (retainedLeaf jump)) jump.dest
    ((jump.regs 0).trans ((body.kept 0 (by decide)).trans zero)) b207e84 b207e85

end Transfer
end JobChannel.HTTPS.Agent.Low
