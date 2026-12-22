import Kernel.Proofs.ByteFrame
import Kernel.Proofs.NicBarEventSplit

namespace Kernel.Proofs.Direct.NicBar
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxHeartbeats 350000

def EventPage := Window 0x1607000 1024
def eventBase (p : Nat) := 0x1607000 + p % 16 * 64
def eventSlot (p : Nat) := Window (eventBase p) 64
def eventAddr (p off : Nat) : Addr := BitVec.ofNat 64 (eventBase p + off)
def eventPhase (p : Nat) := 1 - p / 16 % 2
def eventOwner (p : Nat) (ev : ByteArray) :=
  (field ev 4 1 / 2 * 2 + eventPhase p).toUInt8

structure EventAt (m : Ram) (p : Nat) (ev : ByteArray) : Prop where
  size : ev.size = 64
  owner : peek m (eventAddr p 4) = some (eventOwner p ev)
  data : ∀ i < 64, i ≠ 4 → peek m (eventAddr p i) = some ev[i]!

def EventFree (m : Ram) (p : Nat) : Prop :=
  ∃ v : UInt8, peek m (eventAddr p 4) = some v ∧ v.toNat % 2 ≠ eventPhase p

inductive EventChain (m : Ram) : Nat → Bool → Nat → Bool → Prop
  | nil {h up} : EventChain m h up h up
  | cons {h up p link ev} : EventAt m h ev →
      EventChain m (h+1) (eventLink ev up) p link → EventChain m h up p link

structure EventRing (d : Ena.Device) (m : Ram) (h : Nat) (up : Bool) : Prop where
  used : h ≤ d.ctrl.produced
  reserved : d.ctrl.produced + d.ctrl.pendingEvents.length ≤ d.ctrl.credits
  room : d.ctrl.credits ≤ h+16
  pending : ∀ data ∈ d.ctrl.pendingEvents, data.size = 64
  events : EventChain m h up d.ctrl.produced d.ctrl.link
  free : ∀ p, d.ctrl.produced ≤ p → p < h+16 → EventFree m p
  zero : ∀ p, d.ctrl.produced ≤ p → p < 16 → peek m (eventAddr p 4) = some 0

variable {d : Ena.Device} {h p q : Nat} {up link : Bool} {ev : ByteArray} {m n : Ram}

theorem EventRing.paid (ring : EventRing d m h up) : d.ctrl.produced ≤ d.ctrl.credits :=
  Nat.le_trans (Nat.le_add_right _ _) ring.reserved

theorem EventRing.budget (ring : EventRing d m h up) : DmaRun.EventBudget d :=
  ⟨ring.reserved,by have := ring.used; have := ring.room; omega⟩

theorem eventBounds (p : Nat) : 0x1607000 ≤ eventBase p ∧ eventBase p + 64 ≤ 0x1607400 := by
  unfold eventBase
  omega

theorem eventAddr.slot (p i : Nat) (hi : i < 64) : eventSlot p (eventAddr p i) := by
  have := eventBounds p
  unfold eventSlot Window eventAddr
  rw [addr_nat (by omega)]
  omega

theorem eventSlot.page {a : Addr} (hit : eventSlot p a) : EventPage a := by
  have := eventBounds p
  unfold eventSlot Window at hit
  unfold EventPage Window
  omega

theorem eventSlot.disjoint {a : Addr} (hp : eventSlot p a) (ne : p ≠ q)
    (l : p < q+16) (r : q < p+16) : ¬ eventSlot q a := by
  unfold eventSlot Window eventBase at hp ⊢
  omega

theorem eventOwner.phase (p : Nat) (ev : ByteArray) :
    (eventOwner p ev).toNat % 2 = eventPhase p := by
  change (field ev 4 1 / 2 * 2 + eventPhase p) % 256 % 2 = _
  unfold eventPhase
  omega

theorem EventAt.next (e : EventAt m p ev) : EventFree m (p+16) := by
  have same : eventAddr (p+16) 4 = eventAddr p 4 := by
    unfold eventAddr eventBase
    rw [show (p+16)%16 = p%16 by omega]
  refine ⟨eventOwner p ev,same.symm ▸ e.owner,?_⟩
  rw [eventOwner.phase]
  unfold eventPhase
  omega

theorem EventAt.frame (e : EventAt m p ev) (fr : Frame (eventSlot p) m n) :
    EventAt n p ev :=
  ⟨e.size,(fr _ (eventAddr.slot _ _ (by decide))).trans e.owner,
    fun i hi ne => (fr _ (eventAddr.slot _ _ hi)).trans (e.data i hi ne)⟩

theorem EventFree.frame (e : EventFree m p) (fr : Frame (eventSlot p) m n) :
    EventFree n p := by
  obtain ⟨v,byte,old⟩ := e
  exact ⟨v,(fr _ (eventAddr.slot _ _ (by decide))).trans byte,old⟩

theorem EventChain.le (events : EventChain m h up p link) : h ≤ p := by
  induction events with
  | nil => exact Nat.le_refl _
  | cons _ _ ih => omega

theorem EventChain.frame (events : EventChain m h up p link)
    (fr : ∀ i, h ≤ i → i < p → Frame (eventSlot i) m n) : EventChain n h up p link := by
  induction events with
  | nil => exact .nil
  | cons e rest ih =>
    exact .cons (e.frame (fr _ (Nat.le_refl _) rest.le)) (ih fun i hi => fr _ (by omega))

theorem EventChain.append (events : EventChain m h up p link) (item : EventAt m p ev) :
    EventChain m h up (p+1) (eventLink ev link) := by
  induction events with
  | nil => exact .cons item .nil
  | cons e _ ih => exact .cons e (ih item)

theorem EventRing.initial (empty : d.ctrl.produced = 0) (credits : d.ctrl.credits ≤ 16)
    (down : d.ctrl.link = false) (none : d.ctrl.pendingEvents = [])
    (clear : ∀ p < 16, peek m (eventAddr p 4) = some 0) : EventRing d m 0 false := by
  refine ⟨Nat.zero_le _,by rw [empty,none]; exact Nat.zero_le _,credits,?_,?_,?_,fun p _ => clear p⟩
  · intro data eq
    rw [none] at eq
    contradiction
  · rw [empty,down]
    exact .nil
  · intro p _ hi
    refine ⟨0,clear p hi,?_⟩
    change 0 ≠ eventPhase p
    unfold eventPhase
    omega

theorem EventRing.frame (ring : EventRing d m h up) (fr : Frame EventPage m n) :
    EventRing d n h up :=
  ⟨ring.used,ring.reserved,ring.room,ring.pending,
    ring.events.frame (fun _ _ _ => fr.mono (fun _ => eventSlot.page)),
    fun p lo hi => (ring.free p lo hi).frame (fr.mono fun _ => eventSlot.page),
    fun p lo hi => (fr _ (eventSlot.page (eventAddr.slot p 4 (by decide)))).trans
      (ring.zero p lo hi)⟩

theorem EventRing.carry {z : Ena.Device} (ring : EventRing d m h up)
    (produced : z.ctrl.produced = d.ctrl.produced) (level : z.ctrl.link = d.ctrl.link)
    (paid : d.ctrl.produced + z.ctrl.pendingEvents.length ≤ z.ctrl.credits)
    (room : z.ctrl.credits ≤ h+16)
    (pending : ∀ data ∈ z.ctrl.pendingEvents, data.size = 64)
    (fr : Frame EventPage m n) : EventRing z n h up := by
  have same := ring.frame fr
  refine ⟨?_,?_,room,pending,?_,?_,?_⟩
  · rw [produced]; exact same.used
  · rw [produced]; exact paid
  · rw [produced,level]; exact same.events
  · rw [produced]; exact same.free
  · rw [produced]; exact same.zero

theorem EventRing.enqueue (ring : EventRing d m h up) (sz : ev.size = 64)
    (space : d.ctrl.produced + d.ctrl.pendingEvents.length < d.ctrl.credits) :
    EventRing {d with ctrl := {d.ctrl with pendingEvents := d.ctrl.pendingEvents ++ [ev.data]}}
      m h up := by
  refine ring.carry rfl rfl ?_ ring.room ?_ (.refl _)
  · change d.ctrl.produced + (d.ctrl.pendingEvents ++ [ev.data]).length ≤ d.ctrl.credits
    rw [List.length_append,List.length_singleton]
    omega
  · intro data mem
    change data ∈ d.ctrl.pendingEvents ++ [ev.data] at mem
    rcases List.mem_append.mp mem with old|new
    · exact ring.pending _ old
    · rw [List.mem_singleton.mp new]
      exact sz

theorem EventRing.publish (ring : EventRing d m h up)
    (space : d.ctrl.produced < d.ctrl.credits) (item : EventAt n d.ctrl.produced ev)
    (keep : Frame (fun a => ¬ eventSlot d.ctrl.produced a) m n) :
    EventRing (DmaRun.drained d (eventLink ev d.ctrl.link)) n h up := by
  have used := ring.used
  have room := ring.room
  have away (i : Nat) (lo : h ≤ i) (hi : i < h+16) (ne : i ≠ d.ctrl.produced) :
      Frame (eventSlot i) m n :=
    keep.mono fun _ hit => eventSlot.disjoint hit ne (by omega) (by omega)
  refine ⟨Nat.le_succ_of_le used,?_,room,?_,?_,?_,?_⟩
  · change d.ctrl.produced + 1 + d.ctrl.pendingEvents.tail.length ≤ d.ctrl.credits
    have := ring.reserved
    rw [List.length_tail]
    omega
  · intro data mem
    change data ∈ d.ctrl.pendingEvents.tail at mem
    apply ring.pending
    cases eq : d.ctrl.pendingEvents with
    | nil => rw [eq] at mem; contradiction
    | cons _ _ => rw [eq] at mem; exact List.mem_cons_of_mem _ mem
  · exact (ring.events.frame (fun i lo hi => away i lo (by omega) (by omega))).append item
  · intro i lo hi
    change d.ctrl.produced + 1 ≤ i at lo
    exact (ring.free i (by omega) hi).frame (away i (by omega) hi (by omega))
  · intro i lo hi
    change d.ctrl.produced + 1 ≤ i at lo
    exact (away i (by omega) (by omega) (by omega) _ (eventAddr.slot i 4 (by decide))).trans
      (ring.zero i (by omega) hi)

theorem EventRing.pop (ring : EventRing d m h up) (has : h < d.ctrl.produced) :
    ∃ ev, EventAt m h ev ∧ EventRing d m (h+1) (eventLink ev up) := by
  have chain := ring.events
  generalize last : d.ctrl.produced = p at chain has
  generalize level : d.ctrl.link = link at chain
  cases chain with
  | nil => omega
  | cons e rest =>
    have room := ring.room
    refine ⟨_,e,by omega,ring.reserved,by omega,ring.pending,?_,?_,ring.zero⟩
    · rw [last,level]
      exact rest
    intro i lo hi
    by_cases lt : i < h+16
    · exact ring.free i lo lt
    rw [show i = h+16 by omega]
    exact e.next

end Kernel.Proofs.Direct.NicBar
