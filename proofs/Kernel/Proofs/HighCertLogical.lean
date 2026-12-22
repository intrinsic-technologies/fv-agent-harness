import Kernel.Proofs.HighCertRoot

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open BusMemory BusMemory.High
open X86.Machine.Bindings.PhysicalAccess
open scoped X86.Machine.Hardware Schedule.SlotMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

variable [inst : Bindings] {s : BusCpu} {a p off : Addr} {len n : Nat} {seg : Segment}
variable {l : Address_Translation}

theorem translateHigh (h : High l.linear_address p len) (hm : Walk.Machine inst s)
    (hr : HighRoot s.external.ram s.CR3) (ht : BootPT.Ready s.external.ram)
    (hs : Walk.Supervisor l) (kind : Memory_Access_Type)
    (hn : l.num_bytes = len) (hp : 0 < len) :
    (Translate_Linear_To_Physical.interpreted l kind).run s = (.ok (physical l p),s) := by
  have pos : 0 < l.num_bytes := by omega
  have hi : p.toNat < 2^38 := by have := h.hi; omega
  unfold physical
  split
  · rename_i cross
    let k := 4096 - l.linear_address.toNat % 4096
    have hk : k < len := by unfold k; omega
    have subrange := h.sub k 1 hk
    have first : Walk.Supervisor (firstPageAccess l) := ⟨hs.priv, hs.shadow⟩
    have second : Walk.Supervisor (secondPageAccess l) := ⟨hs.priv, hs.shadow⟩
    have left := HighRoot.high hm hr ht first kind h.lo hi h.offset
    have eq : (secondPageAccess l).linear_address = BitVec.add l.linear_address
        (BitVec.ofNat 64 k) := by
      simp only [secondPageAccess, pageHeadBytes_eq, BitVec.ofInt_natCast, k]
    have off : (secondPageAccess l).linear_address.toNat =
        0xffff800000000000 + (p + BitVec.ofNat 64 k).toNat := by
      rw [eq]
      exact subrange.offset
    have right := HighRoot.high hm hr ht second kind subrange.lo
      (by have := subrange.hi; omega) off
    rw [pageHeadBytes_eq, BitVec.ofInt_natCast]
    exact Walk.cross hm.cr0 pos cross left right
  · exact Walk.single hm.cr0 pos (by omega) (HighRoot.high hm hr ht hs kind h.lo hi h.offset)

theorem linear (h : High a p (n / 8)) (hc : Schedule.SlotCore inst s) (hs : SegAccess seg off a)
    (hp : 0 < n / 8) (align : Memory_Alignment_Type) (ha : AlignmentOk align a (n / 8)) :
    let t : BusCpu := {s with oracle := oracleSkip s.oracle 464}
    (Translate_Logical_To_Linear
      { (logicalAddressFromOracle s.oracle seg s.CPL off).1 with num_bytes := (n / 8 : Nat) }
      align t.CS false).run t = (.ok (accessLinear s seg off a n),t) := by
  let t : BusCpu := {s with oracle := oracleSkip s.oracle 464}
  have ht : Schedule.SlotCore inst t := hc.transfer_eq rfl rfl
  have flat : FlatCode64 t.CS := ht.cs
  obtain ⟨b, hb⟩ := hs.null
  exact translateLogicalToLinear_run_of_checks t
    { (logicalAddressFromOracle s.oracle seg s.CPL off).1 with num_bytes := (n / 8 : Nat) }
    a flat ht.machine.lma (hs.linear t t.CS flat ht.machine.lma) hs.system hs.code b hb
    ht.machine.align ht.machine.lass (h.canonical ht.machine hp false) align
    (by change (0 : Int) < ((n / 8 : Nat) : Int); omega)
    (by change AlignmentOk align a ((n / 8 : Nat) : Int).toNat; rw [Int.toNat_natCast]; exact ha)

theorem access (h : High a p (n / 8)) (hc : Schedule.SlotCore inst s) (hr : HighRoot s.external.ram s.CR3)
    (ht : BootPT.Ready s.external.ram) (hp : 0 < n / 8)
    (seg : Segment) (off : Addr) (kind : Memory_Access_Type) :
    let l := accessLinear s seg off a n
    let t : BusCpu := {s with oracle := oracleSkip s.oracle 464}
    (Translate_Linear_To_Physical.interpreted l kind).run t = (.ok (physical l p),t) ∧
    IdentityAccess (physical l p) p (n / 8) := by
  let l := accessLinear s seg off a n
  let t : BusCpu := {s with oracle := oracleSkip s.oracle 464}
  have hm : Walk.Machine inst t := hc.machine.transfer rfl
  have cpl : l.translation_cpl = 0 := hc.priv
  have hs : Walk.Supervisor l := Walk.Supervisor.of_cpl cpl rfl
  exact ⟨translateHigh (l := l) h hm hr ht hs kind rfl hp,
    layout l p _ rfl (by rw [cpl]; decide)⟩

theorem logical_read (h : High a p (n / 8)) (hc : Schedule.SlotCore inst s)
    (hr : HighRoot s.external.ram s.CR3) (ht : BootPT.Ready s.external.ram) (hs : SegAccess seg off a)
    (width : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64 ∨ n = 128)
    (present : ∀ i, i < n / 8 → (peek s.external.ram (p + BitVec.ofNat 64 i)).isSome)
    (kind : Memory_Access_Type) (read : kind = .Memory_Read ∨ kind = .Memory_Read_Modify_Write)
    (align : Memory_Alignment_Type) (ha : AlignmentOk align a (n / 8)) :
    (Logical_Mem_Read seg off n kind align false).run s =
      (.ok (memLoad s.external.ram p n), dataAccess s "load") := by
  let t : BusCpu := {s with oracle := oracleSkip s.oracle 464}
  have mode := in64BitMode_of_flatCode64 (show FlatCode64 s.CS from hc.cs) hc.machine.lma
  have hp : 0 < n / 8 := by omega
  have lin := linear h hc hs hp align ha
  obtain ⟨tr, bytes⟩ := access h hc hr ht hp seg off kind
  have phys := physicalMemRead_run n (by omega) bytes t (hc.machine.env.smrr t)
    (by intro i hi; rw [bus_present]; exact present i hi)
  rw [h.load] at phys
  unfold Logical_Mem_Read
  rw [accelerated_eq_self]
  unfold Logical_Mem_Read.source
  rcases width with rfl | rfl | rfl | rfl | rfl <;> rcases read with rfl | rfl <;>
  · simp (config := { decide := true }) only [assert_of_true, ↓reduceIte, pure_bind]
    rw [specM_bind_run _ _ (checkReadPermission_run_of_mode s seg mode)]
    try rw [specM_bind_run _ _ (checkWritePermission_run_of_mode s seg mode)]
    rw [specM_bind_run _ _ (createLogicalAddress_run s seg off _ (by decide)),
      specM_bind_run _ _ (show (get : Walk.Action BusCpu).run t = (.ok t,t) from rfl)]
    refine (specM_bind_run _ _ lin).trans ?_
    refine (specM_bind_run _ _ rfl).trans ?_
    refine (specM_bind_run _ _ (checkDataReadBreakpoint_run t _ _ ⟨hc.debug⟩)).trans ?_
    refine (specM_bind_run _ _ tr).trans ?_
    exact phys

theorem logical_write (h : High a p (n / 8)) (hc : Schedule.SlotCore inst s)
    (hr : HighRoot s.external.ram s.CR3) (ht : BootPT.Ready s.external.ram) (hs : SegAccess seg off a)
    (width : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64 ∨ n = 128) (v : BitVec n)
    (present : ∀ i, i < n / 8 → (peek s.external.ram (p + BitVec.ofNat 64 i)).isSome)
    (align : Memory_Alignment_Type) (ha : AlignmentOk align a (n / 8)) (nt : Bool := false) :
    (Logical_Mem_Write (size := n) seg off v align false false .Memory_Type_Unknown nt).run s =
      (.ok (), { (dataAccess s "store") with external := memStore s.external p v }) := by
  let t : BusCpu := {s with oracle := oracleSkip s.oracle 464}
  have mode := in64BitMode_of_flatCode64 (show FlatCode64 s.CS from hc.cs) hc.machine.lma
  have hp : 0 < n / 8 := by omega
  have lin := linear h hc hs hp align ha
  obtain ⟨tr, bytes⟩ := access h hc hr ht hp seg off .Memory_Write
  have phys := physicalMemWrite_run n (by omega) bytes v t (hc.machine.env.smrr t)
    (by intro i hi; rw [bus_present]; exact present i hi)
  unfold Logical_Mem_Write
  rw [accelerated_eq_self]
  unfold Logical_Mem_Write.source
  rcases width with rfl | rfl | rfl | rfl | rfl <;> cases nt <;>
  · simp (config := { decide := true }) only [assert_of_true, ↓reduceIte, pure_bind]
    rw [specM_bind_run _ _ (checkWritePermission_run_of_mode s seg mode),
      specM_bind_run _ _ (createLogicalAddress_run s seg off _ (by decide)),
      specM_bind_run _ _ (show (get : Walk.Action BusCpu).run t = (.ok t,t) from rfl)]
    refine (specM_bind_run _ _ lin).trans ?_
    refine (specM_bind_run _ _ rfl).trans ?_
    refine (specM_bind_run _ _ (checkDataWriteBreakpoint_run t _ _ ⟨hc.debug⟩)).trans ?_
    refine (specM_bind_run _ _ tr).trans ?_
    try rw [bytes.writeBack]
    try simp (config := { decide := true }) only [↓reduceIte]
    exact phys

end Kernel.Proofs.Direct.SlotModel.HighCert
