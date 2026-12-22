import Kernel.Proofs.HighCertPublic
import Kernel.Proofs.NanoTimeAccess
import Kernel.Proofs.NanoTimeJournal
import Kernel.Proofs.NanoTimeReply

namespace Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open Direct.UserCopy.Leaf
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {u : Fin 16} {m n : Ram} {va stop id p : Addr} {x y : View}
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {k l : Nat} {model : PlatformState} {v : UInt8}

def Accepts (m : Ram) (u : Fin 16) (va : Addr) :=
  va.toNat + 16 < 2^64 ∧ Direct.UserCopy.Leaf.Allowed m true u va (va + 16)

theorem checks_frame {huge : Bool} (fr : Frame (SlotInit.pages u) m n)
    (bounds : Bounds huge va stop) (h : Permitted huge true m u va stop) :
    Permitted huge true n u va stop := by
  intro a lo hi align
  have b : Bounds huge a stop := ⟨Nat.le_trans bounds.lo lo,align,hi,bounds.hi⟩
  rw [b.test_frame fr]
  exact h a lo hi align

theorem Accepts.frame (h : Accepts m u va) (fr : Frame (SlotInit.pages u) m n) :
    Accepts n u va := by
  have fit : va.toNat + (16 : Addr).toNat < 2^64 := h.1
  have lt := Direct.UserCopy.Access.nonempty (show (16 : Addr) ≠ 0 by decide) fit
  refine ⟨h.1,?_⟩
  rcases h.2 with ⟨lo,hi,scan⟩ | ⟨lo,hi,scan⟩
  · exact .inl ⟨lo,hi,checks_frame fr (page_bounds lo lt hi) scan⟩
  · exact .inr ⟨lo,hi,checks_frame fr (page_bounds lo lt (Nat.le_trans hi (cap_limit u))) scan⟩

theorem Prepared.accepts (h : Prepared u x y) (dst : destination y = va) :
    Writable u y ↔ Accepts x.ram u va := by
  have fr := h.tables.mono (UserState.pages_area u)
  rw [← dst]
  change Accepts y.ram u (destination y) ↔ _
  exact ⟨fun a => a.frame (fun p hp => (fr p hp).symm),fun a => a.frame fr⟩

def elapsedNs (e : PlatformEnv) (k l : Nat) : Nat :=
  (e.clock.sample l - e.clock.sample k).toNat * 1000 / 2900

def timespecByte (e : PlatformEnv) (k l : Nat) (id : Addr) (a : Nat) : UInt8 :=
  let ns := elapsedNs e k l
  if a < 8 then
    octet (BitVec.ofNat 64 (ns / 1000000000 +
      if id = 0 then e.bootEpochSec.toBitVec.toNat else 0)) a
  else octet (BitVec.ofNat 64 (ns % 1000000000)) (a-8)

theorem ClockBase.field (base : ClockBase e sig model k x.ram) (sel : selector x = id)
    (l a : Nat) : fieldByte x (e.clock.sample l) a = timespecByte e k l id a := by
  obtain ⟨sec,ns,lt⟩ := fields_value x (e.clock.sample l) base.rate
  rw [base.boot,base.epoch,sel] at sec
  rw [base.boot] at ns
  unfold fieldByte timespecByte elapsedNs
  dsimp only
  split
  · exact congrArg (fun t => octet t a) (BitVec.eq_of_toNat_eq sec)
  · apply congrArg (fun t => octet t (a-8))
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat,← ns,Nat.mod_eq_of_lt (by omega)]

def Target (m : Ram) (u : Fin 16) (e : PlatformEnv) (k : Nat) (id va p : Addr)
    (v : UInt8) : Prop :=
  ∃ l a, a < 16 ∧ userByteAddress m u (va.toNat+a) true p ∧ v = timespecByte e k l id a

theorem Prepared.target (h : Prepared u x y) (image : UserState.Image x.ram)
    (base : ClockBase e sig model k y.ram) (sel : selector y = id) (dst : destination y = va)
    (log : StoreAt u y (e.clock.sample l) p v) :
    Target x.ram u e k id va p v := by
  obtain ⟨a,ha,addr,value⟩ := log
  refine ⟨l,a,ha,?_,value.trans (base.field sel l a)⟩
  have fr : Frame (c6iMetalLayout.slotTables u).contains x.ram y.ram :=
    h.tables.mono fun _ hp => (UserState.PageReads.slot hp).1
  have walk : walkUserVa y.ram (c6iMetalLayout.slotPml4 u) (va.toNat+a) =
      walkUserVa x.ram (c6iMetalLayout.slotPml4 u) (va.toNat+a) :=
    (image.slots u).holds.walk_frame fr _ _ _ _
  unfold userByteAddress at addr
  rw [dst,walk] at addr
  exact addr

theorem Target.protect (hw : valid w) : HighCert.Protects w (Target m u e k id va) := by
  rintro p v ⟨l,a,ha,addr,_⟩
  have hp := userByteAddress_in_slot addr
  rintro (imm | key | outside)
  · have high := (UserState.slot_high hp).1
    unfold Direct.imm inText inRO at imm
    omega
  · exact slot_public hw hp key
  · exact outside (.inr (.inr (.inr (.inr (.inl ⟨u,hp⟩)))))

end Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
