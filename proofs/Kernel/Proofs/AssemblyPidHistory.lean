import Kernel.Proofs.ProcessRunRoles
import Kernel.Proofs.LoaderBoundarySlot

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open ProcessRun (lm field RoleStep BootTable free_not_live)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def pidCounter (x : PlatformState) : Nat :=
  (memLoad x.cpu.external 0x20d1f4 32).toNat

def pidOf (x : PlatformState) (v : Fin 16) : Nat := (field x v lm.procPidOff).toNat

def NewPid (s : TraceStates) (t : Nat) (v : Fin 16) : Prop :=
  pidOf (s (t+1)) v < pidCounter (s (t+1)) ∧
  (∀ j, j ≤ t → (s j).cpu.CPL = 3 → ∀ u, live lm (s j) u → pidOf (s j) u < pidOf (s (t+1)) v) ∧
  (∀ u, u ≠ v → field (s (t+1)) u lm.procStateOff ≠ 0 → pidOf (s (t+1)) u < pidOf (s (t+1)) v)

def Origin (s : TraceStates) (k : Nat) (v : Fin 16) : Prop :=
  ∃ (p : Fin 16) (f t : Nat), f ≤ t ∧ t < k ∧ p ≠ v ∧
    Transport.entered pin s f p ∧ regRax (s f).cpu = 22 ∧ field (s f) p lm.procCanForkOff ≠ 0 ∧
    (∀ u, f < u → u ≤ t+1 → (s u).cpu.CPL = 0) ∧
    field (s t) v lm.procStateOff = 0 ∧
    field (s (t+1)) v 696 = field (s f) p lm.procPidOff ∧ NewPid s t v ∧
    ∀ r, t < r → r ≤ k → live lm (s r) v ∧ pidOf (s r) v = pidOf (s k) v

def SinceUser (s : TraceStates) (j : Nat) : Prop := ∃ f, f ≤ j ∧ (s f).cpu.CPL = 3

def NewInSlot (s : TraceStates) (k : Nat) (v : Fin 16) : Prop :=
  ∀ j, j ≤ k → SinceUser s j → live lm (s j) v → pidOf (s j) v < pidOf (s (k+1)) v

structure PidHistory (s : TraceStates) (k : Nat) : Prop where
  bound : ∀ v, live lm (s k) v → pidOf (s k) v < pidCounter (s k)
  past : ∀ j, j ≤ k → SinceUser s j → ∀ v, live lm (s j) v →
    pidOf (s j) v < pidCounter (s k)
  continuous : ∀ j, j ≤ k → SinceUser s j → ∀ v, live lm (s j) v → live lm (s k) v →
    pidOf (s k) v = pidOf (s j) v → ∀ t, j ≤ t → t ≤ k → live lm (s t) v
  origin : ∀ v, live lm (s k) v → 3 ≤ v.val → Origin s k v

variable {s : TraceStates} {j t k u : Nat} {v : Fin 16}

theorem PidHistory.same (h : PidHistory s k) (i : Nat) (le : i ≤ k) (user : (s i).cpu.CPL = 3) :
    ∀ v, live lm (s i) v → live lm (s k) v → pidOf (s k) v = pidOf (s i) v →
      ∀ r, i ≤ r → r ≤ k → live lm (s r) v :=
  h.continuous i le ⟨i,Nat.le_refl _,user⟩

theorem PidHistory.start (first : Kernel.Proofs.Checked.FirstUser s k) (table : BootTable (s k))
    (count : LoaderBoundary.PidBound (s k).cpu.external) : PidHistory s k := by
  have below : ∀ v, live lm (s k) v → pidOf (s k) v < pidCounter (s k) := by
    intro i alive
    have small : i.val < 3 := Nat.lt_of_not_ge fun ge => free_not_live (table.free i ge) alive
    have init : 4 ≤ pidCounter (s k) := count.1
    apply Nat.lt_of_lt_of_le _ init
    unfold pidOf
    rw [(table.role i small).2.2.pid]
    change (i.val + 1) % 4294967296 < 4
    omega
  have only : ∀ j, j ≤ k → SinceUser s j → j = k := by
    rintro i le ⟨f,fi,user⟩
    exact (Nat.eq_or_lt_of_le le).resolve_right fun lt => first.2 f (Nat.lt_of_le_of_lt fi lt) user
  refine ⟨below,?_,?_,?_⟩
  · intro i le user
    obtain rfl := only i le user
    exact below
  · intro i le user a _ now _ r lo hi
    have eq := only i le user
    have atK : r = k := by omega
    exact atK.symm ▸ now
  · intro v alive big
    exact (free_not_live (table.free v big) alive).elim

theorem PidHistory.allocate (h : PidHistory s u)
    (quiet : ∀ r, u < r → r ≤ k → (s r).cpu.CPL ≠ 3)
    (pid : pidOf (s (k+1)) v = pidCounter (s u))
    (inc : pidCounter (s u) < pidCounter (s (k+1))) :
    pidOf (s (k+1)) v < pidCounter (s (k+1)) ∧
    ∀ j, j ≤ k → (s j).cpu.CPL = 3 → ∀ x, live lm (s j) x → pidOf (s j) x < pidOf (s (k+1)) v := by
  refine ⟨pid.symm ▸ inc,?_⟩
  intro i le user x old
  have before : i ≤ u := Nat.le_of_not_lt fun gt => quiet i gt le user
  rw [pid]
  exact h.past i before ⟨i,Nat.le_refl _,user⟩ x old

theorem Origin.extend (h : Origin s k v) (now : live lm (s (k+1)) v)
    (same : pidOf (s (k+1)) v = pidOf (s k) v) : Origin s (k+1) v := by
  obtain ⟨p,f,t,ft,tk,pv,entered,nr,cap,kernel,free,parent,fresh,keep⟩ := h
  refine ⟨p,f,t,ft,by omega,pv,entered,nr,cap,kernel,free,parent,fresh,?_⟩
  intro r lo hi
  rcases Nat.eq_or_lt_of_le hi with rfl | lt
  · exact ⟨now,rfl⟩
  obtain ⟨alive,eq⟩ := keep r lo (Nat.le_of_lt_succ lt)
  exact ⟨alive,eq.trans same.symm⟩

theorem PidHistory.advance (h : PidHistory s k) (roles : RoleStep (s k) (s (k+1)))
    (inc : pidCounter (s k) ≤ pidCounter (s (k+1)))
    (new : ∀ v, field (s k) v lm.procStateOff = 0 → live lm (s (k+1)) v →
      NewPid s k v ∧ NewInSlot s k v ∧ Origin s (k+1) v) :
    PidHistory s (k+1) := by
  have below : ∀ v, live lm (s (k+1)) v → pidOf (s (k+1)) v < pidCounter (s (k+1)) := by
    intro i alive
    rcases roles i alive with ⟨old,eq⟩ | ⟨_,free,_⟩
    · have keep : pidOf (s (k+1)) i = pidOf (s k) i := congrArg UInt32.toNat eq.pid
      rw [keep]
      exact Nat.lt_of_lt_of_le (h.bound i old) inc
    exact (new i free alive).1.1
  refine ⟨below,?_,?_,?_⟩
  · intro i le user a old
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · exact below a old
    exact Nat.lt_of_lt_of_le (h.past i (Nat.le_of_lt_succ lt) user a old) inc
  intro i _ user a old now eq r lo hi
  rcases Nat.eq_or_lt_of_le hi with rfl | lt
  · exact now
  have past := Nat.le_of_lt_succ lt
  have prior := Nat.le_trans lo past
  rcases roles a now with ⟨alive,same⟩ | ⟨_,free,_⟩
  · have keep : pidOf (s (k+1)) a = pidOf (s k) a := congrArg UInt32.toNat same.pid
    exact h.continuous i prior user a old alive (keep.symm.trans eq) r lo past
  · exact (Nat.ne_of_lt ((new a free now).2.1 i prior user old) eq.symm).elim
  · intro v alive big
    rcases roles v alive with ⟨old,same⟩ | ⟨_,free,_⟩
    · exact (h.origin v old big).extend alive (congrArg UInt32.toNat same.pid)
    · exact (new v free alive).2.2

theorem PidHistory.kept (h : PidHistory s k) (roles : RoleStep (s k) (s (k+1)))
    (keep : Frame (Window 0x20d1f4 4) (s k).cpu.external (s (k+1)).cpu.external)
    (survives : ∀ v, live lm (s (k+1)) v → live lm (s k) v) : PidHistory s (k+1) := by
  refine h.advance roles ?_ fun i free up => (free_not_live free (survives i up)).elim
  have inside : Inside (Window 0x20d1f4 4) 0x20d1f4 4 :=
    ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩
  unfold pidCounter
  rw [keep.load (n := 32) inside]
  exact Nat.le_refl _

end Kernel.Proofs.Direct.NetRun
