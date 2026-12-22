import Kernel.Proofs.UcAccessPhysical

namespace Kernel.Proofs.Direct.SlotUc

open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def Mapping (inst : Bindings) (m : Ram) (root : Addr) : Prop :=
  letI : Bindings := inst
  ∀ {t : BusCpu}, Walk.Machine inst t → t.CR3 = root → t.external.ram = m →
    ∀ {l : Address_Translation}, Walk.Supervisor l → ∀ access : Memory_Access_Type,
      (access = .Memory_Read ∨ access = .Memory_Write) → UcWalk.Mapped l.linear_address →
      (Translate l access).run t = (.ok (UcWalk.result l l.linear_address),t)

variable [inst : Bindings] {s : BusCpu} {a off : Addr} {n : Nat} {seg : Segment}

theorem linear (h : UcWalk.Range a (n / 8)) (hm : Walk.Machine inst s) (flat : FlatCode64 s.CS)
    (hs : SegAccess seg off a)
    (hp : 0 < n / 8) (align : Memory_Alignment_Type) (ha : AlignmentOk align a (n / 8)) :
    let t : BusCpu := {s with oracle := oracleSkip s.oracle 464}
    (Translate_Logical_To_Linear
      { (logicalAddressFromOracle s.oracle seg s.CPL off).1 with num_bytes := (n / 8 : Nat) }
      align t.CS false).run t = (.ok (accessLinear s seg off a n),t) := by
  let t : BusCpu := {s with oracle := oracleSkip s.oracle 464}
  have ht : Walk.Machine inst t := hm.transfer rfl
  obtain ⟨b, hb⟩ := hs.null
  exact translateLogicalToLinear_run_of_checks t
    { (logicalAddressFromOracle s.oracle seg s.CPL off).1 with num_bytes := (n / 8 : Nat) }
    a flat ht.lma (hs.linear t t.CS flat ht.lma) hs.system hs.code b hb
    ht.align ht.lass (ht.canonical_low a _ hp h.low false) align
    (by change (0 : Int) < ((n / 8 : Nat) : Int); omega)
    (by change AlignmentOk align a ((n / 8 : Nat) : Int).toNat; rw [Int.toNat_natCast]; exact ha)

theorem Mapping.access (map : Mapping inst s.external.ram s.CR3) (h : UcWalk.Range a (n / 8))
    (machine : Walk.Machine inst s) (priv : s.CPL = 0) (hp : 0 < n / 8)
    (seg : Segment) (off : Addr) (kind : Memory_Access_Type)
    (allowed : kind = .Memory_Read ∨ kind = .Memory_Write) :
    let l := accessLinear s seg off a n
    let t : BusCpu := {s with oracle := oracleSkip s.oracle 464}
    (Translate_Linear_To_Physical.interpreted l kind).run t = (.ok (UcWalk.physical l),t) := by
  let l := accessLinear s seg off a n
  let t : BusCpu := {s with oracle := oracleSkip s.oracle 464}
  have hm : Walk.Machine inst t := machine.transfer rfl
  have cpl : l.translation_cpl = 0 := priv
  have hs : Walk.Supervisor l := Walk.Supervisor.of_cpl cpl rfl
  have tr := map hm rfl rfl hs kind allowed (h.mapped hp)
  refine Walk.single hm.cr0 ?_ ?_ tr
  · change (0 : Int) < ((n / 8 : Nat) : Int)
    omega
  · change (a.toNat : Int) % 4096 + ((n / 8 : Nat) : Int) ≤ 4096
    have := h.2
    omega

theorem Mapping.read (map : Mapping inst s.external.ram s.CR3) (h : UcWalk.Range a (n / 8))
    (machine : Walk.Machine inst s) (flat : FlatCode64 s.CS) (priv : s.CPL = 0)
    (debug : Prelude.DR7.BreakpointsDisabled s.DR7) (hs : SegAccess seg off a)
    (width : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64)
    (present : ∀ i, i < n / 8 → (peek s.external.ram (a + BitVec.ofNat 64 i)).isSome)
    (align : Memory_Alignment_Type) (ha : AlignmentOk align a (n / 8)) :
    (Logical_Mem_Read seg off n .Memory_Read align false).run s =
      (.ok (memLoad s.external a n), dataAccess s "load") := by
  let t : BusCpu := {s with oracle := oracleSkip s.oracle 464}
  have mode := in64BitMode_of_flatCode64 flat machine.lma
  have hp : 0 < n / 8 := by omega
  have lin := linear h machine flat hs hp align ha
  have tr := map.access h machine priv hp seg off .Memory_Read (.inl rfl)
  have hm : Walk.Machine inst t := machine.transfer rfl
  have phys := UcWalk.physical_read (l := accessLinear s seg off a n) hm priv n (by omega) present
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
    refine (specM_bind_run _ _ (checkDataReadBreakpoint_run t _ _ debug)).trans ?_
    refine (specM_bind_run _ _ tr).trans ?_
    exact phys

theorem Mapping.write (map : Mapping inst s.external.ram s.CR3) (h : UcWalk.Range a (n / 8))
    (machine : Walk.Machine inst s) (flat : FlatCode64 s.CS) (priv : s.CPL = 0)
    (debug : Prelude.DR7.BreakpointsDisabled s.DR7) (hs : SegAccess seg off a)
    (width : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64) (v : BitVec n)
    (present : ∀ i, i < n / 8 → (peek s.external.ram (a + BitVec.ofNat 64 i)).isSome)
    (align : Memory_Alignment_Type) (ha : AlignmentOk align a (n / 8)) (nt : Bool := false) :
    (Logical_Mem_Write (size := n) seg off v align false false .Memory_Type_Unknown nt).run s =
      (.ok (), { (dataAccess s "store") with external := memStore s.external a v }) := by
  let t : BusCpu := {s with oracle := oracleSkip s.oracle 464}
  have mode := in64BitMode_of_flatCode64 flat machine.lma
  have hp : 0 < n / 8 := by omega
  have lin := linear h machine flat hs hp align ha
  have tr := map.access h machine priv hp seg off .Memory_Write (.inr rfl)
  have hm : Walk.Machine inst t := machine.transfer rfl
  have phys := UcWalk.physical_write (l := accessLinear s seg off a n) hm priv v (by omega) present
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
    refine (specM_bind_run _ _ (checkDataWriteBreakpoint_run t _ _ debug)).trans ?_
    refine (specM_bind_run _ _ tr).trans ?_
    exact phys

end Kernel.Proofs.Direct.SlotUc
