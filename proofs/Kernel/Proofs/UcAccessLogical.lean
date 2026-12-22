import Kernel.Proofs.UcAccessPhysical
import Kernel.Proofs.UcWalk

namespace Kernel.Proofs.Direct.UcWalk

open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable [inst : Bindings] {s : BusCpu} {a off : Addr} {n : Nat} {seg : Segment}

theorem Range.linear (h : Range a (n / 8)) (hc : Core inst s) (hs : SegAccess seg off a)
    (hp : 0 < n / 8) (align : Memory_Alignment_Type) (ha : AlignmentOk align a (n / 8)) :
    let t : BusCpu := {s with oracle := oracleSkip s.oracle 464}
    (Translate_Logical_To_Linear
      { (logicalAddressFromOracle s.oracle seg s.CPL off).1 with num_bytes := (n / 8 : Nat) }
      align t.CS false).run t = (.ok (accessLinear s seg off a n),t) := by
  let t : BusCpu := {s with oracle := oracleSkip s.oracle 464}
  have ht : Core inst t := hc.transfer_eq rfl rfl
  have flat : FlatCode64 t.CS := ht.cs
  obtain ⟨b, hb⟩ := hs.null
  exact translateLogicalToLinear_run_of_checks t
    { (logicalAddressFromOracle s.oracle seg s.CPL off).1 with num_bytes := (n / 8 : Nat) }
    a flat ht.machine.lma (hs.linear t t.CS flat ht.machine.lma) hs.system hs.code b hb
    ht.machine.align ht.machine.lass (ht.machine.canonical_low a _ hp h.low false) align
    (by change (0 : Int) < ((n / 8 : Nat) : Int); omega)
    (by change AlignmentOk align a ((n / 8 : Nat) : Int).toNat; rw [Int.toNat_natCast]; exact ha)

theorem Range.access (h : Range a (n / 8)) (hc : Core inst s) (hr : s.CR3 = 0x1a00000)
    (boot : BootPT.Ready s.external.ram) (slots : Slots s.external.ram) (hp : 0 < n / 8)
    (seg : Segment) (off : Addr) (kind : Memory_Access_Type)
    (allowed : kind = .Memory_Read ∨ kind = .Memory_Write) :
    let l := accessLinear s seg off a n
    let t : BusCpu := {s with oracle := oracleSkip s.oracle 464}
    (Translate_Linear_To_Physical.interpreted l kind).run t = (.ok (physical l),t) := by
  let l := accessLinear s seg off a n
  let t : BusCpu := {s with oracle := oracleSkip s.oracle 464}
  have hm : Walk.Machine inst t := hc.machine.transfer rfl
  have cpl : l.translation_cpl = 0 := hc.priv
  have hs : Walk.Supervisor l := Walk.Supervisor.of_cpl cpl rfl
  have tr := identity hm hr boot slots hs kind allowed (h.mapped hp)
  refine Walk.single hm.cr0 ?_ ?_ tr
  · change (0 : Int) < ((n / 8 : Nat) : Int)
    omega
  · change (a.toNat : Int) % 4096 + ((n / 8 : Nat) : Int) ≤ 4096
    have := h.2
    omega

theorem logical_read (h : Range a (n / 8)) (hc : Core inst s) (hr : s.CR3 = 0x1a00000)
    (boot : BootPT.Ready s.external.ram) (slots : Slots s.external.ram) (hs : SegAccess seg off a)
    (width : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64)
    (present : ∀ i, i < n / 8 → (peek s.external.ram (a + BitVec.ofNat 64 i)).isSome)
    (align : Memory_Alignment_Type) (ha : AlignmentOk align a (n / 8)) :
    (Logical_Mem_Read seg off n .Memory_Read align false).run s =
      (.ok (memLoad s.external a n), dataAccess s "load") := by
  let t : BusCpu := {s with oracle := oracleSkip s.oracle 464}
  have mode := in64BitMode_of_flatCode64 (show FlatCode64 s.CS from hc.cs) hc.machine.lma
  have hp : 0 < n / 8 := by omega
  have lin := h.linear hc hs hp align ha
  have tr := h.access hc hr boot slots hp seg off .Memory_Read (.inl rfl)
  have hm : Walk.Machine inst t := hc.machine.transfer rfl
  have phys := physical_read (l := accessLinear s seg off a n) hm hc.priv n (by omega) present
  unfold Logical_Mem_Read
  rw [accelerated_eq_self]
  unfold Logical_Mem_Read.source
  rcases width with rfl | rfl | rfl | rfl <;>
  · simp (config := { decide := true }) only [assert_of_true, ↓reduceIte, pure_bind]
    rw [specM_bind_run _ _ (checkReadPermission_run_of_mode s seg mode),
      specM_bind_run _ _ (createLogicalAddress_run s seg off _ (by decide)),
      specM_bind_run _ _ (show (get : Walk.Action BusCpu).run t = (.ok t,t) from rfl)]
    refine (specM_bind_run _ _ lin).trans ?_
    refine (specM_bind_run _ _ rfl).trans ?_
    refine (specM_bind_run _ _ (checkDataReadBreakpoint_run t _ _ ⟨hc.debug⟩)).trans ?_
    refine (specM_bind_run _ _ tr).trans ?_
    exact phys

theorem logical_write (h : Range a (n / 8)) (hc : Core inst s) (hr : s.CR3 = 0x1a00000)
    (boot : BootPT.Ready s.external.ram) (slots : Slots s.external.ram) (hs : SegAccess seg off a)
    (width : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64) (v : BitVec n)
    (present : ∀ i, i < n / 8 → (peek s.external.ram (a + BitVec.ofNat 64 i)).isSome)
    (align : Memory_Alignment_Type) (ha : AlignmentOk align a (n / 8)) (nt : Bool := false) :
    (Logical_Mem_Write (size := n) seg off v align false false .Memory_Type_Unknown nt).run s =
      (.ok (), { (dataAccess s "store") with external := memStore s.external a v }) := by
  let t : BusCpu := {s with oracle := oracleSkip s.oracle 464}
  have mode := in64BitMode_of_flatCode64 (show FlatCode64 s.CS from hc.cs) hc.machine.lma
  have hp : 0 < n / 8 := by omega
  have lin := h.linear hc hs hp align ha
  have tr := h.access hc hr boot slots hp seg off .Memory_Write (.inr rfl)
  have hm : Walk.Machine inst t := hc.machine.transfer rfl
  have phys := physical_write (l := accessLinear s seg off a n) hm hc.priv v (by omega) present
  unfold Logical_Mem_Write
  rw [accelerated_eq_self]
  unfold Logical_Mem_Write.source
  rcases width with rfl | rfl | rfl | rfl <;> cases nt <;>
  · simp (config := { decide := true }) only [assert_of_true, ↓reduceIte, pure_bind]
    rw [specM_bind_run _ _ (checkWritePermission_run_of_mode s seg mode),
      specM_bind_run _ _ (createLogicalAddress_run s seg off _ (by decide)),
      specM_bind_run _ _ (show (get : Walk.Action BusCpu).run t = (.ok t,t) from rfl)]
    refine (specM_bind_run _ _ lin).trans ?_
    refine (specM_bind_run _ _ rfl).trans ?_
    refine (specM_bind_run _ _ (checkDataWriteBreakpoint_run t _ _ ⟨hc.debug⟩)).trans ?_
    refine (specM_bind_run _ _ tr).trans ?_
    exact phys

end Kernel.Proofs.Direct.UcWalk
