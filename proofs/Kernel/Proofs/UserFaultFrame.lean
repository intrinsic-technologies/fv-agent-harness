import Kernel.Proofs.Certificate

namespace Kernel.Proofs.Direct.UserFault
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option pp.structureInstances false

structure Payload where
  debug : Bool
  ss : Addr
  rsp : Addr
  flags : Addr
  cs : Addr
  rip : Addr
  error : Option Addr

namespace Payload

def ofState (s : BusCpu) (debug : Bool) (flags rip : Addr) (error : Option Addr) : Payload :=
  ⟨debug, s.SS.selector.zeroExtend 64, regRsp s, flags, s.CS.selector.zeroExtend 64, rip, error⟩

def pos (d : Payload) : Nat → Addr
  | 0 => if d.debug then 0x1220000 else 0x1240000
  | n+1 => d.pos n - 8

def sp (d : Payload) := if d.error.isSome then d.pos 6 else d.pos 5

def words (d : Payload) : List (Addr × Addr) :=
  [(d.pos 1,d.ss), (d.pos 2,d.rsp), (d.pos 3,d.flags), (d.pos 4,d.cs), (d.pos 5,d.rip)] ++
    (match d.error with | none => [] | some e => [(d.pos 6,e)])

def stores (d : Payload) (u : Uart.Bus) : Uart.Bus :=
  d.words.foldl (fun b w => memStore b w.1 w.2) u

def journal (d : Payload) := d.words.flatMap (fun w => BusMemory.entries w.1 w.2)

theorem inside (d : Payload) (k : Nat) (hk : k < 6) :
    Inside (TrapFrameBytes Kernel.Spec.Layout.c6iMetalLayout) (d.pos k - 8) 8 := by
  have core :
      (0x123ffd0 ≤ (d.pos k - 8).toNat ∧ (d.pos k - 8).toNat + 8 ≤ 0x1240000) ∨
      (0x121ffd0 ≤ (d.pos k - 8).toNat ∧ (d.pos k - 8).toNat + 8 ≤ 0x1220000) := by
    have small : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases small with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [pos] <;> cases d.debug <;> decide
  refine ⟨by omega,by omega,?_⟩
  intro p lo hi
  change (0x123ffd0 ≤ p.toNat ∧ p.toNat < 0x1240000) ∨
    (0x121ffd0 ≤ p.toNat ∧ p.toNat < 0x1220000)
  omega

theorem word_inside (d : Payload) (w : Addr × Addr) (h : w ∈ d.words) :
    Inside (TrapFrameBytes Kernel.Spec.Layout.c6iMetalLayout) w.1 8 := by
  unfold words at h
  cases err : d.error <;> simp only [err,List.cons_append,List.nil_append,
    List.mem_cons,List.not_mem_nil,or_false] at h
  · rcases h with rfl | rfl | rfl | rfl | rfl
    · exact d.inside 0 (by decide)
    · exact d.inside 1 (by decide)
    · exact d.inside 2 (by decide)
    · exact d.inside 3 (by decide)
    · exact d.inside 4 (by decide)
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact d.inside 0 (by decide)
    · exact d.inside 1 (by decide)
    · exact d.inside 2 (by decide)
    · exact d.inside 3 (by decide)
    · exact d.inside 4 (by decide)
    · exact d.inside 5 (by decide)

theorem dest (d : Payload) {p : Addr} {b : UInt8} (hx : (p,b) ∈ d.journal) :
    TrapFrameBytes Kernel.Spec.Layout.c6iMetalLayout p := by
  obtain ⟨w,hw,hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨i,hi,rfl,_⟩ := (BusMemory.entry_iff _ _ _ _).mp hx
  exact (d.word_inside w hw).byte i hi

theorem frame (d : Payload) (u : Uart.Bus) :
    Frame (fun p => ¬ TrapFrameBytes Kernel.Spec.Layout.c6iMetalLayout p) u.ram (d.stores u).ram := by
  have good : ∀ w ∈ d.words, Inside (TrapFrameBytes Kernel.Spec.Layout.c6iMetalLayout) w.1 8 := d.word_inside
  unfold stores
  generalize d.words = ws at good ⊢
  induction ws generalizing u with
  | nil => exact Frame.refl _
  | cons w ws ih =>
    rw [List.foldl_cons]
    exact (bus_store_frame _ _ _ ((good w (.head _)).apart (fun _ h => h))).trans
      (ih _ (fun x hx => good x (.tail _ hx)))

theorem backed (d : Payload) (u : Uart.Bus) (p : Addr) (hp : (peek u.ram p).isSome) :
    (peek (d.stores u).ram p).isSome := by
  unfold stores
  generalize d.words = ws
  induction ws generalizing u with
  | nil => exact hp
  | cons w ws ih =>
    rw [List.foldl_cons]
    exact ih _ (BusMemory.store_present _ _ _ _ hp)

theorem pair (d : Payload) {u v : Uart.Bus} {P : Addr → Prop} (h : Frame P u.ram v.ram) :
    Frame P (d.stores u).ram (d.stores v).ram := by
  unfold stores
  generalize d.words = ws
  induction ws generalizing u v with
  | nil => exact h
  | cons w ws ih =>
    rw [List.foldl_cons,List.foldl_cons]
    apply ih
    rw [bus_store_ram,bus_store_ram]
    exact h.storeBoth _ _

theorem logs (d : Payload) (u : Uart.Bus) :
    (d.stores u).storesRev = d.journal.reverse ++ u.storesRev ∧
    (d.stores u).writesRev = u.writesRev ∧ (d.stores u).status = u.status := by
  have good : ∀ w ∈ d.words, Inside (TrapFrameBytes Kernel.Spec.Layout.c6iMetalLayout) w.1 8 := d.word_inside
  unfold stores journal
  generalize d.words = ws at good ⊢
  induction ws generalizing u with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons w ws ih =>
    obtain ⟨store,quiet,status⟩ := ih (memStore u w.1 w.2) (fun x hx => good x (.tail _ hx))
    have sub := BusMemory.exact_log u w.1 w.2 (good w (.head _)).1
    rw [List.foldl_cons,store,quiet,status,sub.1,sub.2,BusMemory.status,
      List.flatMap_cons,List.reverse_append,List.append_assoc]
    exact ⟨rfl,rfl,rfl⟩

end Payload
end Kernel.Proofs.Direct.UserFault
