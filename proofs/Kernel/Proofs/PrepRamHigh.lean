import Kernel.Proofs.PrepRam
import Kernel.Proofs.BusMemoryHighLogical

namespace Kernel.Proofs.Direct.PrepRam.High
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement
open scoped X86.Machine.Hardware
open BusMemory.High (physical layout position)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

variable {a p : Addr} {len n : Nat}
variable [inst : Bindings] {s : RamState} {l : Address_Translation}

theorem translate (h : BusMemory.High l.linear_address p len) (hm : Machine inst s)
    (hr : s.CR3 = 0x1a00000) (ht : BootPT.Ready s.external)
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
    have left := PrepRam.high hm hr ht first kind h.lo hi h.offset
    have eq : (secondPageAccess l).linear_address = BitVec.add l.linear_address
        (BitVec.ofNat 64 k) := by
      simp only [secondPageAccess, pageHeadBytes_eq, BitVec.ofInt_natCast, k]
    have off : (secondPageAccess l).linear_address.toNat =
        0xffff800000000000 + (p + BitVec.ofNat 64 k).toNat := by
      rw [eq]
      exact subrange.offset
    have right := PrepRam.high hm hr ht second kind subrange.lo
      (by have := subrange.hi; omega) off
    rw [pageHeadBytes_eq, BitVec.ofInt_natCast]
    exact Walk.cross hm.cr0 pos cross left right
  · exact Walk.single hm.cr0 pos (by omega) (PrepRam.high hm hr ht hs kind h.lo hi h.offset)

variable {off : Addr} {seg : Segment}

theorem canonical (h : BusMemory.High a p len) (hm : Machine inst s) (hp : 0 < len)
    (ignore : Bool) :
    (Is_Canonical_Wrt_Paging_Mode a ((len : Int) * 8) ignore).run s = (.ok true,s) := by
  obtain ⟨_, bound, offset⟩ := h
  apply hm.canonical a len hp (position a (by omega))
  apply position
  have add := addr_sum a len (by omega)
  rw [BitVec.toNat_sub_of_le (by simp only [BitVec.le_def, BitVec.toNat_ofNat]; omega)]
  simp only [BitVec.toNat_ofNat]
  omega

theorem linear (h : BusMemory.High a p (n / 8)) (hc : Core inst s) (hs : SegAccess seg off a)
    (hp : 0 < n / 8) (align : Memory_Alignment_Type) (ha : AlignmentOk align a (n / 8)) :
    let t : RamState := {s with oracle := oracleSkip s.oracle 464}
    (Translate_Logical_To_Linear
      { (logicalAddressFromOracle s.oracle seg s.CPL off).1 with num_bytes := (n / 8 : Nat) }
      align t.CS false).run t = (.ok (accessLinear s seg off a n),t) := by
  let t : RamState := {s with oracle := oracleSkip s.oracle 464}
  have ht : Core inst t := hc.transfer_eq rfl rfl
  have flat : FlatCode64 t.CS := ht.cs ▸ kcs_flat
  obtain ⟨b, hb⟩ := hs.null
  exact translateLogicalToLinear_run_of_checks t
    { (logicalAddressFromOracle s.oracle seg s.CPL off).1 with num_bytes := (n / 8 : Nat) }
    a flat ht.machine.lma (hs.linear t t.CS flat ht.machine.lma) hs.system hs.code b hb
    ht.machine.align ht.machine.lass (canonical h ht.machine hp false) align
    (by change (0 : Int) < ((n / 8 : Nat) : Int); omega)
    (by change AlignmentOk align a ((n / 8 : Nat) : Int).toNat; rw [Int.toNat_natCast]; exact ha)

theorem access (h : BusMemory.High a p (n / 8)) (hc : Core inst s) (hp : 0 < n / 8)
    (seg : Segment) (off : Addr) (kind : Memory_Access_Type) :
    let l := accessLinear s seg off a n
    let t : RamState := {s with oracle := oracleSkip s.oracle 464}
    (Translate_Linear_To_Physical.interpreted l kind).run t = (.ok (physical l p),t) ∧
    IdentityAccess (physical l p) p (n / 8) := by
  let l := accessLinear s seg off a n
  let t : RamState := {s with oracle := oracleSkip s.oracle 464}
  have hm : Machine inst t := hc.machine.transfer rfl
  have cpl : l.translation_cpl = 0 := hc.priv
  have hs : Walk.Supervisor l := Walk.Supervisor.of_cpl cpl rfl
  exact ⟨translate (l := l) h hm hc.root hc.tables hs kind rfl hp,
    layout l p _ rfl (by rw [cpl]; decide)⟩

theorem logical_write (h : BusMemory.High a p (n / 8)) (hc : Core inst s)
    (hs : SegAccess seg off a)
    (width : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64 ∨ n = 128) (v : BitVec n)
    (present : ∀ i, i < n / 8 → (peek s.external (p + BitVec.ofNat 64 i)).isSome)
    (align : Memory_Alignment_Type) (ha : AlignmentOk align a (n / 8)) (nt : Bool := false) :
    (Logical_Mem_Write (size := n) seg off v align false false .Memory_Type_Unknown nt).run s =
      (.ok (), { (dataAccess s "store") with external := memStore s.external p v }) := by
  let t : RamState := {s with oracle := oracleSkip s.oracle 464}
  have mode := in64BitMode_of_flatCode64 (show FlatCode64 s.CS from hc.cs ▸ kcs_flat) hc.machine.lma
  have hp : 0 < n / 8 := by omega
  have lin := linear h hc hs hp align ha
  obtain ⟨tr, bytes⟩ := access h hc hp seg off .Memory_Write
  have phys := physicalMemWrite_run n (by omega) bytes v t (hc.machine.env.smrr t)
    present
  unfold Logical_Mem_Write
  rw [accelerated_eq_self]
  unfold Logical_Mem_Write.source
  rcases width with rfl | rfl | rfl | rfl | rfl <;> cases nt <;>
  · simp (config := { decide := true }) only [assert_of_true, ↓reduceIte, pure_bind]
    rw [specM_bind_run _ _ (checkWritePermission_run_of_mode s seg mode),
      specM_bind_run _ _ (createLogicalAddress_run s seg off _ (by decide)),
      specM_bind_run _ _ (show (get : Action RamState).run t = (.ok t,t) from rfl)]
    refine (specM_bind_run _ _ lin).trans ?_
    refine (specM_bind_run _ _ rfl).trans ?_
    refine (specM_bind_run _ _ (checkDataWriteBreakpoint_run t _ _ ⟨hc.debug⟩)).trans ?_
    refine (specM_bind_run _ _ tr).trans ?_
    try rw [bytes.writeBack]
    try simp (config := { decide := true }) only [↓reduceIte]
    exact phys

end Kernel.Proofs.Direct.PrepRam.High
