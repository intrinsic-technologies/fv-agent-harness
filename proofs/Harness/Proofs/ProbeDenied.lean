import Harness.Proofs.ProbeHuge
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
variable {stop pos : Nat} {write : Bool} {p : Word}

theorem Block.leaf {kill : List (BitVec 5)} (b : Block r k n root p kill)
    (ok : ∀ j, callee j → j ≠ 5 → j ∉ kill) : LeafSteps r k (k+n) :=
  ⟨b.still,fun j saved ne => b.kept j (ok j saved ne)⟩

theorem hugeTest (o : Ordinary r) (h : Reached r k root 0x207e60)
    (si : reg (stage r k) 6 = num (pos/hugePageSize*hugePageSize))
    (r8 : reg (stage r k) 8 = 0xfffffffe00000000)
    (cx : (reg (stage r k) 1).setWidth 32 = hugeMask write)
    (di : reg (stage r k) 7 = c6iMetalLayout.slotPml4 who + 0x23000)
    (hh : hugeVa who pos)
    (rd : Backed (r.state k).cpu.external (Hybrid.entryAddr who pos) 4) :
    Block r k 5 root 0x207e72 [9] ∧
    cc (stage r (k+5)) 4 = hugeHasPerm (r.state k).cpu.external who pos write := by
  have a := op207e60 o h
  have b := op207e64 o a.dest
  have addr : reg (stage r (k+2)) 7 + (reg (stage r (k+2)) 9 <<< 0) + 0 =
      Hybrid.entryAddr who pos := by
    rw [b.val,a.val,si,r8,BitVec.shiftLeft_zero,BitVec.shiftLeft_zero,
      addZero,addZero,b.other 7 (by decide),a.other 7 (by decide),di]
    exact hugeTestAddr hh
  have mv := hugeWordMove (write := write) hh (a.still.trans b.still).high.ram
  have c := op207e68 o b.dest (by rw [addr]; exact mv.1 rd)
  have d := op207e6c o c.dest
  obtain ⟨t,z⟩ := op207e6f o d.dest
  refine ⟨⟨((a.still.trans b.still).trans (c.still.trans d.still)).trans t.still,t.dest,?_⟩,?_⟩
  · intro j ne
    have neq : j ≠ 9 := fun eq => ne (by rw [eq]; decide)
    rw [t.regs j,d.other j neq,c.other j neq,b.other j neq,a.other j neq]
  · rw [z,lo,lo,d.other 1 (by decide),c.other 1 (by decide),b.other 1 (by decide),
      a.other 1 (by decide),cx,d.val,trim32,lo,c.val,trim32,addr,maskTest32]
    exact mv.2

theorem hugeNext (o : Ordinary r) (h : Reached r k root 0x207e72)
    (ok : cc (stage r k) 4 = true)
    (si : reg (stage r k) 6 = num (pos/hugePageSize*hugePageSize))
    (dx : reg (stage r k) 2 = num stop)
    (more : hugeFollowing pos < stop) (bd : stop < 2^64) :
    Block r k 4 root 0x207e60 [6] ∧
      reg (stage r (k+4)) 6 = num (hugeFollowing pos) := by
  have j := cond8 o h 5 0x10 false (by rw [ccNotZero,ok]; rfl) b207e72 (by decide)
  have a := op207e74 o j.dest
  obtain ⟨t,f⟩ := op207e7b o a.dest
  have step : reg (stage r (k+2)) 6 = num (hugeFollowing pos) := by
    rw [a.val,j.regs 6,si]
    exact num_add _ hugePageSize
  have flag : cc (stage r (k+3)) 2 = true := by
    rw [ccBelow f,step,a.other 2 (by decide),j.regs 2,dx,wordNat (by omega),
      wordNat bd,decide_eq_true more]
  have next := cond8 o t.dest 2 0xe0 true flag b207e7e (by decide)
  refine ⟨⟨(j.still.trans a.still).trans (t.still.trans next.still),next.dest,?_⟩,?_⟩
  · intro i ni
    rw [next.regs i,t.regs i,a.other i (fun eq => ni (by rw [eq]; decide)),j.regs i]
  · rw [next.regs 6,t.regs 6,step]

theorem hugeFail (o : Ordinary r) (h : Reached r k root 0x207e72)
    (denied : cc (stage r k) 4 = false)
    (ax : reg (stage r k) 0 = 0xfffffffffffffff2) :
    LeafSteps r k (k+1) ∧ Reached r (k+1) root 0x207e84 ∧
    reg (stage r (k+1)) 0 = 0xfffffffffffffff2 := by
  have j := cond8 o h 5 0x10 true (by rw [ccNotZero,denied]; rfl) b207e72 (by decide)
  exact ⟨retainedLeaf j,j.dest,(j.regs 0).trans ax⟩

theorem baseFail (o : Ordinary r) (h : Reached r k root 0x207d92)
    (denied : cc (stage r k) 4 = false) :
    LeafSteps r k (k+2) ∧ Reached r (k+2) root 0x207e8d ∧
    reg (stage r (k+2)) 0 = 0xfffffffffffffff2 := by
  have j := cond32 o h 5 0xee true (by rw [ccNotZero,denied]; rfl) b207d92 (by decide)
  have m := op207e86 o j.dest
  exact ⟨(retainedLeaf j).trans (changedLeaf m (by decide)),m.dest,m.val⟩

end Transfer
end JobChannel.HTTPS.Agent.Low
