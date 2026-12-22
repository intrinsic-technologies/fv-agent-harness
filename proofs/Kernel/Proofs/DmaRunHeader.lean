import Kernel.Proofs.FlowCertAdminPublish
import Kernel.Proofs.NicAdminAcq
import Kernel.Proofs.BusMemoryWords
import Kernel.Proofs.Loop

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Service.Shadow (octets)
open NicAdmin (slot publish rejected)
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
openEnaInternals

variable {cfg : Ena.Config} {m : Ram}

structure AcqHeader (m : Ram) (h : Nat) (i : Ena.Input) (id code : Nat) : Prop where
  ident : memLoad m (bump (slot h)) 16 =
    BitVec.ofNat 16 ((id + (if i.badCommandId then 1 else 0)) % 4096)
  status : memLoad m (bump (slot h) + 2) 8 = BitVec.ofNat 8 code
  flags : memLoad m (bump (slot h) + 3) 8 =
    BitVec.ofNat 8 ((if i.badAdminPhase then 0 else 1) + (if i.badAdminFlags then 2 else 0))
  extended : memLoad m (bump (slot h) + 4) 16 = BitVec.ofNat 16 i.adminExtended.toNat
  head : memLoad m (bump (slot h) + 6) 16 = 0

theorem load_octets (m : Ram) (a n v : Nat) (width : n % 8 = 0)
    (fits : a + n / 8 ≤ 2^64) (bound : v < 2^n) :
    memLoad (put m a (n/8) (octets v)) (bump a) n = BitVec.ofNat n v := by
  apply BusMemory.ValueAt.ram _ width
  intro i hi
  unfold bump
  rw [peek_put _ _ _ _ _ fits,← BitVec.ofNat_add,addr_nat (by omega),ite_eq_left (by omega),
      Nat.add_sub_cancel_left,storedByte,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
  rfl

theorem load_apart {m : Ram} {a k p n : Nat} {f : Nat → UInt8}
    (fits : a+k ≤ 2^64) (limit : p+n/8 ≤ 2^64) (sep : p+n/8 ≤ a ∨ a+k ≤ p) :
    memLoad (put m a k f) (bump p) n = memLoad m (bump p) n := by
  apply memLoad_congr
  intro i hi
  change (peek _ _).getD 0 = (peek _ _).getD 0
  unfold bump
  rw [peek_put _ _ _ _ _ fits,← BitVec.ofNat_add,addr_nat (by omega),ite_eq_right (by omega)]

private def acqRam (m : Ram) (a id code flags ext : Nat) : Ram :=
  let m := put m a 2 (octets id)
  let m := put m (a+2) 1 (octets code)
  let m := if ext == 0 then m else put m (a+4) 2 (octets ext)
  let m := put m (a+6) 2 (octets 0)
  put m (a+3) 1 (octets flags)

private theorem stored (m : Ram) (a id code flags ext : Nat)
    (limit : a+8 ≤ 2^64) (hid : id < 65536) (hc : code < 256)
    (hf : flags < 256) (he : ext < 65536)
    (zero : memLoad m (bump (a+4)) 16 = 0) :
    let r := acqRam m a id code flags ext
    memLoad r (bump a) 16 = BitVec.ofNat 16 id ∧
    memLoad r (bump (a+2)) 8 = BitVec.ofNat 8 code ∧
    memLoad r (bump (a+3)) 8 = BitVec.ofNat 8 flags ∧
    memLoad r (bump (a+4)) 16 = BitVec.ofNat 16 ext ∧
    memLoad r (bump (a+6)) 16 = 0 := by
  dsimp only [acqRam]
  refine ⟨?_,?_,?_,?_,?_⟩
  · split
    all_goals
      repeat rw [load_apart (by omega) (by omega) (by omega)]
      exact load_octets _ _ 16 _ rfl (by omega) hid
  · split
    all_goals
      repeat rw [load_apart (by omega) (by omega) (by omega)]
      exact load_octets _ _ 8 _ rfl (by omega) hc
  · exact load_octets _ _ 8 _ rfl (by omega) hf
  · split
    · rename_i eq
      have val := beq_iff_eq.mp eq
      repeat rw [load_apart (by omega) (by omega) (by omega)]
      rw [zero,val]
      rfl
    · repeat rw [load_apart (by omega) (by omega) (by omega)]
      exact load_octets _ _ 16 _ rfl (by omega) he
  · rw [load_apart (by omega) (by omega) (by omega)]
    exact load_octets _ _ 16 0 rfl (by omega) (by decide)

private theorem publish_ram (dma : cfg.dma = c6iMetalLayout.nicDma)
    (i : Ena.Input) (h id code : Nat) (s : Kernel.Proofs.Checked.Ena.Step cfg m) (small : h < 13) :
    (publish i h id code s).ram = acqRam s.ram (slot h)
      ((id + (if i.badCommandId then 1 else 0)) % 4096) code
      ((if i.badAdminPhase then 0 else 1) + (if i.badAdminFlags then 2 else 0))
      i.adminExtended.toNat := by
  obtain ⟨lo,hi⟩ := NicAdmin.slot_range h
  have write (t : Kernel.Proofs.Checked.Ena.Step cfg m) {a n : Nat} (v : Nat) (l : slot h ≤ a)
      (r : a + n ≤ slot h + 64) : (putField t a n v).ram = put t.ram a n (octets v) :=
    (NicAdmin.acq_field dma _ _ (by omega) (by omega)).2
  have phase' : phase h 32 = 1 := by unfold phase; rw [Nat.div_eq_of_lt (by omega)]
  have mark : (if rejected i code then withCtrl s {s.nic.ctrl with failed := true}
      else s).ram = s.ram := by split <;> rfl
  dsimp only [publish,acqRam]
  rw [phase',write _ (a := slot h+3) (n := 1) _ (by omega) (by omega),
      write _ (a := slot h+6) (n := 2) _ (by omega) (by omega)]
  by_cases ext : (i.adminExtended.toNat == 0) = true
  all_goals
    first
    | rw [ite_eq_left ext,ite_eq_left ext]
    | rw [ite_eq_right ext,ite_eq_right ext,
        write _ (a := slot h+4) (n := 2) _ (by omega) (by omega)]
    rw [write _ (a := slot h+2) (n := 1) _ (by omega) (by omega),
        write _ (a := slot h) (n := 2) _ (by omega) (by omega),mark] <;> rfl

theorem publish_header (dma : cfg.dma = c6iMetalLayout.nicDma)
    (i : Ena.Input) (h id code : Nat) (s : Kernel.Proofs.Checked.Ena.Step cfg m) (small : h < 13)
    (fit : code < 256) (zero : memLoad s.ram (bump (slot h) + 4) 16 = 0) :
    AcqHeader (publish i h id code s).ram h i id code := by
  have top : slot h + 64 ≤ 0x1602800 := (NicAdmin.slot_range h).2
  have flags : ((if i.badAdminPhase then 0 else 1) + (if i.badAdminFlags then 2 else 0)) < 256 :=
    by split <;> split <;> decide
  rw [show bump (slot h) + 4 = bump (slot h+4) from bump_add _ 4] at zero
  rw [publish_ram dma i h id code s small]
  obtain ⟨a,b,c,d,e⟩ := stored s.ram (slot h)
    ((id + (if i.badCommandId then 1 else 0)) % 4096) code _ i.adminExtended.toNat
    (by omega) (by omega) fit flags i.adminExtended.toBitVec.isLt zero
  refine ⟨a,?_,?_,?_,?_⟩
  · rw [show bump (slot h) + 2 = bump (slot h+2) from bump_add _ 2]; exact b
  · rw [show bump (slot h) + 3 = bump (slot h+3) from bump_add _ 3]; exact c
  · rw [show bump (slot h) + 4 = bump (slot h+4) from bump_add _ 4]; exact d
  · rw [show bump (slot h) + 6 = bump (slot h+6) from bump_add _ 6]; exact e

end Kernel.Proofs.Direct.DmaRun
