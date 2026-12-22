import Harness.Proofs.VmShrink
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device Pipes Loop Sched SchedVendor X86Proofs.VM
variable {r : KernelRun} {k l n i : Nat} {p q sp ret root w a : Word} {slot : Fin 16}

namespace VmClock

variable {j : Nat}

structure GrowData (r : KernelRun) (k : Nat) (root : Word) (s : Fin 16) (start stop : Nat) : Prop where
  bound : stop ≤ 16384
  fixed : Direct.HighTables (fixedTable s) root (M r k)
  page : ∀ j, start ≤ j → j < stop → MapData r k root s j

theorem physNat (s : Fin 16) (lt : i < 16384) :
    (physAt s i).toNat = (c6iMetalLayout.slotBase s).toNat + i*4096 ∧ 2^32 ≤ (physAt s i).toNat := by
  have b := (by decide +kernel : ∀ s : Fin 16, 2^32 ≤ (c6iMetalLayout.slotBase s).toNat) s
  have eq : (physAt s i).toNat = (c6iMetalLayout.slotBase s).toNat + i*4096 := (pageBudget s i lt).1
  exact ⟨eq,by omega⟩

theorem fixedSame (tr : Trail r k l (vmMask slot sp i n)) (hi : n ≤ 16384)
    (top : sp.toNat ≤ 0x1600000) :
    ∀ x, fixedTable slot x → (M r l)[x]? = (M r k)[x]? := by
  intro x hx
  apply tr.byte x (.inr (.inl hx.1))
  have b : 0x1a00000 ≤ x.toNat ∧ x.toNat < 0x21a00000 := hx.1
  have miss := hx.2
  unfold area at miss
  rintro (stack|⟨u,_,lt,hit⟩)
  · unfold localStack at stack
    omega
  have a := physNat slot (i := u) (by omega)
  have e := pteNat slot (i := u) (by omega)
  have c := fieldNat slot (j := 760) (by decide)
  unfold pairMask area at hit
  omega

theorem directSame (tr : Trail r k l (vmMask slot sp i n)) (hi : n ≤ 16384)
    (top : sp.toNat ≤ 0x1600000) (map : Direct.Mapped r k root)
    (fixed : Direct.HighTables (fixedTable slot) root (M r k)) : Direct.Mapped r l root := by
  letI := binding r k
  have high := fixed.of_agree (fixedSame tr hi top)
  have update : Direct.Enabled root (stage r l) := by
    refine ⟨map.width,fun pa hp => ((getMemoryType_readOnly pa 0 (stage r k)).2 (stage r l) tr.ctrl.1).trans
      (map.typed pa hp),?_⟩
    rw [stage_ram]
    intro pa lo bd
    obtain ⟨path,h⟩ := high pa lo bd
    exact ⟨path,h.entries,h.valid,h.resolves,h.writable,h.supervisor,h.pat,
      fun x hx u hu => (h.frozen x hx u hu).1⟩
  exact @Direct.Enabled.mk (binding r l) root _ update.width update.typed update.high

theorem GrowData.next (data : GrowData r k root slot i n)
    (tr : Trail r k l (vmMask slot sp i j)) (top : sp.toNat ≤ 0x1600000)
    (lo : i ≤ j) (hi : j < n) :
    MapData r l root slot j ∧ (absent (M r l) slot j ↔ absent (M r k) slot j) := by
  have d := data.page j lo hi
  have bd := d.lt
  have fld := fieldNat slot (j := 760) (by decide)
  have cur := pteNat slot bd
  have phys := physNat slot bd
  have past : j ≤ 16384 := Nat.le_of_lt bd
  have tab : kernelPaths slot (M r l) := fun b hb =>
    (d.paths b hb).of_agree (fixedSame tr past top)
  have row : Transfer.Row slot (M r l) := by
    apply d.row.preserveLow
    intro x hx
    apply tr.byte x (.inl (by omega))
    rintro (stk|⟨u,_,lt,hit⟩)
    · unfold localStack at stk; omega
    have a := physNat slot (i := u) (by omega)
    have e := pteNat slot (i := u) (by omega)
    unfold pairMask area at hit
    omega
  have rd := movePte tr bd d.rd (by
    intro y hy
    unfold area at hy
    rintro (stk|⟨u,_,lt,hit⟩)
    · unfold localStack at stk; omega
    have a := physNat slot (i := u) (by omega)
    have e := pteNat slot (i := u) (by omega)
    unfold pairMask area at hit
    omega)
  refine ⟨⟨bd,d.base,tab,row,rd.1,directSame tr past top d.direct data.fixed,
    d.page.lo,d.page.hi,d.page.align,?_⟩,rd.2⟩
  intro t ht
  have pos := d.page.addr ht
  have eq : (M r l)[physAt slot j + num t]? = (M r k)[physAt slot j + num t]? := by
    apply tr.byte _ (.inr (.inr (by omega)))
    rintro (stk|⟨u,_,lt,hit⟩)
    · unfold localStack at stk; omega
    have a := physNat slot (i := u) (by omega)
    have e := pteNat slot (i := u) (by omega)
    unfold pairMask area at hit
    omega
  rw [eq]
  exact d.page.live t ht

theorem vmAppend (tr : Trail r k l (vmMask slot sp i j)) (lo : i ≤ j)
    {m : Nat} (step : Trail r l m (mapMask slot j sp)) :
    Trail r k m (vmMask slot sp i (j+1)) := by
  apply Trail.trans (l := l)
  · apply tr.widen
    rintro y (stk|⟨u,ge,lt,hit⟩)
    · exact .inl stk
    · exact .inr ⟨u,ge,by omega,hit⟩
  · apply step.widen
    rintro y (stk|hit)
    · exact .inl stk
    · exact .inr ⟨j,lo,by omega,hit⟩

end VmClock
end JobChannel.HTTPS.Agent.Low
