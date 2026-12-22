import Harness.Proofs.HugeMapData
import Harness.Proofs.HugeOffsets
import Harness.Proofs.VmMapCalls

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

open Kernel.Spec.PageTable

variable {j : Nat}

def hugeVmMask (s : Fin 16) (sp : Word) (start stop y : Nat) :=
  localStack sp y ∨ ∃ j, start ≤ j ∧ j < stop ∧
    (area (hugePhys s j) hugePageSize y ∨ pairMask s (hugePde s j) y)

structure HugeGrowData (r : KernelRun) (k : Nat) (root : Word) (s : Fin 16) (start stop : Nat) : Prop where
  bound : stop ≤ Hybrid.hugePages s
  fixed : Direct.HighTables (fixedTable s) root (M r k)
  page : ∀ j, start ≤ j → j < stop → HugeMapData r k root s j

theorem hugeVmAbove (tr : Trail r k l (hugeVmMask slot sp i n)) (hi : n ≤ Hybrid.hugePages slot)
    (bot : 0x1200000 ≤ sp.toNat) : Above (M r l) (M r k) sp := by
  intro x lo lim
  apply tr.byte x (.inl lim)
  rintro (stk|⟨j,_,lt,hit⟩)
  · exact Nat.not_lt_of_ge lo stk.2
  have jb := Nat.lt_of_lt_of_le lt hi
  have pde := hugePdeBounds slot (Nat.lt_of_lt_of_le jb (Hybrid.hugePages_le slot))
  have fld := fieldNat slot (j := 760) (by decide)
  have phys := (hugePhysBounds jb).2.2.1
  unfold pairMask area at hit
  omega

theorem hugeFixedSame (tr : Trail r k l (hugeVmMask slot sp i n)) (hi : n ≤ Hybrid.hugePages slot)
    (top : sp.toNat ≤ 0x1600000) :
    ∀ x, fixedTable slot x → (M r l)[x]? = (M r k)[x]? := by
  intro x hx
  apply tr.byte x (.inr (.inl hx.1))
  have b : 0x1a00000 ≤ x.toNat ∧ x.toNat < 0x21a00000 := hx.1
  rintro (stack|⟨u,ge,lt,hit⟩)
  · unfold localStack at stack; omega
  rcases hit with phys|pte
  · have := (hugePhysBounds (Nat.lt_of_lt_of_le lt hi)).2.2.1
    exact Nat.not_lt_of_ge (Nat.le_trans this phys.1) (by omega)
  have bound := hugeTouchedBounds slot (i := i) (n := n-i) (by omega) (y := x.toNat)
    (pte.elim (fun h => .inr ⟨u,ge,by omega,h⟩) Or.inl)
  rcases bound with count|⟨_,_,bad⟩
  · have := fieldNat slot (j := 760) (by decide)
    unfold area at count
    omega
  · exact hx.2 bad

theorem hugeDirectSame (tr : Trail r k l (hugeVmMask slot sp i n)) (hi : n ≤ Hybrid.hugePages slot)
    (top : sp.toNat ≤ 0x1600000) (map : Direct.Mapped r k root)
    (fixed : Direct.HighTables (fixedTable slot) root (M r k)) : Direct.Mapped r l root := by
  letI := binding r k
  have high := fixed.of_agree (hugeFixedSame tr hi top)
  have update : Direct.Enabled root (stage r l) := by
    refine ⟨map.width,fun pa hp => ((getMemoryType_readOnly pa 0 (stage r k)).2 (stage r l) tr.ctrl.1).trans
      (map.typed pa hp),?_⟩
    rw [stage_ram]
    intro pa lo bd
    obtain ⟨path,h⟩ := high pa lo bd
    exact ⟨path,h.entries,h.valid,h.resolves,h.writable,h.supervisor,h.pat,
      fun x hx u hu => (h.frozen x hx u hu).1⟩
  exact @Direct.Enabled.mk (binding r l) root _ update.width update.typed update.high

theorem hugeRowLow {mem mem' : Ram} (s : HugeData slot mem)
    (eq : ∀ x : Word, x.toNat < 0x20d210 → mem'[x]? = mem[x]?) : HugeData slot mem' := by
  have bd := (by decide : ∀ j : Fin 16, ((num j.val <<< 3) + 0x20d0a0).toNat + 8 ≤ 0x20d210) slot
  refine ⟨s.toRow.preserveLow eq,Eq.trans ?_ s.slotSize,
    ⟨s.sizeRead.lo,s.sizeRead.hi,?_⟩⟩
  apply loadEq
  intro b hb
  exact eq _ (by rw [Pipes.small_add (by omega)]; omega)

  intro j hj
  rw [eq _ (by rw [s.sizeRead.addr hj]; omega)]
  exact s.sizeRead.live j hj

theorem HugeGrowData.next (data : HugeGrowData r k root slot i n)
    (tr : Trail r k l (hugeVmMask slot sp i j)) (top : sp.toNat ≤ 0x1600000)
    (lo : i ≤ j) (hi : j < n) :
    HugeMapData r l root slot j ∧ (hugeAbsent (M r l) slot j ↔ hugeAbsent (M r k) slot j) := by
  have d := data.page j lo hi
  have bd := d.lt
  have cap := Hybrid.hugePages_le slot
  have fld := fieldNat slot (j := 760) (by decide)
  have cur := hugePdeBounds slot (i := j) (by omega)
  have phys := hugePhysBounds bd
  have tab : kernelPaths slot (M r l) := fun b hb =>
    (d.paths b hb).of_agree (hugeFixedSame tr (Nat.le_of_lt bd) top)
  have row : HugeData slot (M r l) := by
    apply hugeRowLow d.row
    intro x hx
    apply tr.byte x (.inl (by omega))
    rintro (stk|⟨u,_,lt,hit⟩)
    · unfold localStack at stk; omega
    have a := hugePhysBounds (s := slot) (i := u) (by omega)
    have e := hugePdeBounds slot (i := u) (by omega)
    unfold pairMask area at hit
    omega
  have rd := moveHugePde tr (by omega) d.rd (by
    intro y hy
    unfold area at hy
    rintro (stk|⟨u,_,lt,hit⟩)
    · unfold localStack at stk; omega
    have a := hugePhysBounds (s := slot) (i := u) (by omega)
    have e := hugePdeBounds slot (i := u) (by omega)
    unfold pairMask area at hit
    omega)
  refine ⟨⟨bd,d.base,tab,row,rd.1,hugeDirectSame tr (Nat.le_of_lt bd) top d.direct data.fixed,?_⟩,rd.2⟩
  intro b hb
  have pg := d.page b hb
  refine ⟨pg.lo,pg.hi,pg.align,?_⟩
  intro t ht
  have pos := pg.addr ht
  have eq : (M r l)[hugePhys slot j + num (4096*b) + num t]? =
      (M r k)[hugePhys slot j + num (4096*b) + num t]? := by
    have addr := hugePhysByte bd (4096*b) (by unfold hugePageSize; omega)
    rw [addr.1] at pos
    have small := phys.2.2.2
    unfold hugePageSize at small
    apply tr.byte _ (.inr (.inr (by omega)))
    rintro (stk|⟨u,_,lt,hit⟩)
    · unfold localStack at stk; omega
    have a := hugePhysBounds (s := slot) (i := u) (by omega)
    have e := hugePdeBounds slot (i := u) (by omega)
    unfold pairMask area at hit
    unfold hugePageSize at phys a hit
    omega
  rw [eq]
  exact pg.live t ht

theorem hugeVmAppend (tr : Trail r k l (hugeVmMask slot sp i j)) (lo : i ≤ j)
    {m : Nat} (step : Trail r l m (hugeMapMask slot j sp)) :
    Trail r k m (hugeVmMask slot sp i (j+1)) := by
  apply Trail.trans (l := l)
  · apply tr.widen
    rintro y (stk|⟨u,ge,lt,hit⟩)
    · exact .inl stk
    · exact .inr ⟨u,ge,by omega,hit⟩
  · apply step.widen
    rintro y (stk|hit)
    · exact .inl stk
    · exact .inr ⟨j,lo,by omega,hit⟩

theorem HugeGrowData.low (data : HugeGrowData r k root slot i n) (tr : Trail r k l (localStack sp))
    (top : sp.toNat ≤ 0x1600000) : HugeGrowData r l root slot i n := by
  have mid : Trail r k l (hugeVmMask slot sp 0 0) := tr.widen (fun _ hit => .inl hit)
  refine ⟨data.bound,data.fixed.of_agree (hugeFixedSame mid (Nat.zero_le _) top),?_⟩
  intro v ge lt
  exact ((data.page v ge lt).low tr (by unfold localStack; omega)).1

end VmClock
end JobChannel.HTTPS.Agent.Low
