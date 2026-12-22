import Kernel.Proofs.PrepMsrKillStores
import Kernel.Proofs.ProcessRunSurvivors
import Kernel.Proofs.PrepMsrKillStack

namespace Kernel.Proofs.Direct.SlotModel.Kill
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun (fieldAddr RoleBytes)
open Kernel.Proofs.Direct.SlotModel.ProcessRun (ExitSaved)
open Kernel.Proofs.Direct.SlotModel.ProcessRun.Orphan
open Kernel.Proofs.Direct.Schedule (procTF procTF_nat procTF_inside)
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 8192
set_option pp.structureInstances false

variable {m n : Ram} {p i : Fin 16} {x y : View} {r : Regs}

theorem visitVictim (diff : parent m i ≠ pid m i) (u : Fin 16) :
    parent (visit m i u) i = parent m i ∧ pid (visit m i u) i = pid m i := by
  by_cases eq : u = i
  · subst u
    unfold visit
    rw [ite_eq_right diff,ite_self]
    exact ⟨rfl,rfl⟩
  have off (a : Ram) : parent (detach a u) i = parent a i :=
    parent_write (off := 696) a u i 0#32 (by decide) (.inl eq)
  have clear (a : Ram) : parent (free a u) i = parent a i :=
    (off _).trans (parent_write (off := 688) a u i 0#64 (by decide) (.inl eq))
  unfold visit
  split
  · exact ⟨rfl,rfl⟩
  split
  · split
    · exact ⟨(clear _).trans (off m),
        identity_pid ((detach_identity m i u).trans (free_identity _ eq))⟩
    · exact ⟨off m,identity_pid (detach_identity m i u)⟩
  · exact ⟨rfl,rfl⟩

theorem scanVictim (diff : parent m i ≠ pid m i) (left : Nat) :
    parent (scan i left m) i = parent m i := by
  induction left generalizing m with
  | zero => rfl
  | succ left ih =>
    have hit := visitVictim diff (cursor left)
    have next : parent (visit m i (cursor left)) i ≠ pid (visit m i (cursor left)) i := by
      rw [hit.1,hit.2]
      exact diff
    exact (ih next).trans hit.1

theorem Victim.parented (v : Victim p i m) (f : Family m) :
    Kernel.Proofs.Direct.SlotModel.ProcessRun.Orphan.parent (scan i 16 m) i ≠ 0 := by
  have diff : Kernel.Proofs.Direct.SlotModel.ProcessRun.Orphan.parent m i ≠ pid m i := by
    intro self
    have eq : pidWord m p = pidWord m i := v.parent.symm.trans self
    exact (Nat.ne_of_lt v.younger) (congrArg BitVec.toNat eq)
  have age := (f p (by rw [v.caller]; decide)).2.1
  rw [scanVictim diff]
  change parentWord m i ≠ 0
  rw [v.parent]
  intro zero
  rw [zero] at age
  exact Nat.not_lt_zero _ age

theorem Family.afterScan (f : Family m) (v : Victim p i m) :
    Family (result m i 9) := by
  apply f.retain
  · apply counter_eq
    apply (result_fixed m i 9).mono
    intro q h
    unfold Window at h
    unfold fixed Window
    exact ⟨fun _ => by omega,by omega⟩
  · intro t used
    obtain ⟨old,eq,st⟩ := result_used (m := m) (i := i) (t := t) (code := 9)
      (active_state v.live).1 used
    exact ⟨old,eq,result_parent _ _ _ _,st.imp_right fun z => .inr (.inr z)⟩

theorem scanCaller (p i : Fin 16) (m : Ram) :
    Frame (CallerBytes p) m (result m i 9) := by
  apply (result_fixed m i 9).mono
  intro q h
  unfold fixed Window
  rcases h with high | tf
  · unfold Window at high
    exact ⟨fun _ => by omega,by omega⟩
  · unfold Window at tf
    rw [procTF_nat] at tf
    constructor
    · intro t
      by_cases eq : t.val = p.val <;> omega
    · by_cases eq : i.val = p.val <;> omega

theorem scanSaved (mem : Frame Inputs (result m i 9) n)
    (exit : ExitSaved r base 0x201e09 m) (caller : Kill.Saved p x y m) :
    ExitSaved r base 0x201e09 n ∧ Kill.Saved p x y n := by
  constructor
  · apply exit.frame stack.area
    refine Frame.trans (m' := result m i 9) ((result_fixed m i 9).mono ?_) (mem.mono ?_)
    · intro q h
      have := stack.lo
      unfold Window at h
      unfold fixed Window
      exact ⟨fun _ => by omega,by omega⟩
    · exact fun _ h => Workspace.input (stack.area.inside.2.2 _ h.1 h.2)
  · apply caller.frame
    apply (scanCaller p i m).trans
    apply mem.mono
    rintro q (high | tf)
    · unfold Window at high
      exact Workspace.input (.inr (.inl (by omega)))
    · exact .inl ((procTF_inside p).2.2 q tf.1 tf.2)

theorem scanResult (mem : Frame Inputs (result m i 9) n)
    (v : Victim p i m) (f : Family m) :
    Family n ∧ stateWord n p = 1 ∧ pidWord n p = pidWord m p ∧
    stateWord n i = 3 ∧ pidWord n i = pidWord m i ∧
    parentWord n i = pidWord m p ∧ memLoad n (fieldAddr i 720) 32 = 9 := by
  have live : state m p ≠ 3 := (active_state (.inl v.caller)).2
  have kept := result_peer 9 (Ne.symm v.distinct) live
  have zombie : state (result m i 9) i = 3 := (result_state m i 9).trans
    (ite_eq_right (v.parented f))
  have identityAt := result_used (m := m) (i := i) (t := i) (code := 9)
    (active_state v.live).1 (by rw [zombie]; decide)
  have roles : Frame RoleBytes (result m i 9) n := mem.mono fun _ h => .inl (Direct.ProcessRun.role_workspace h)
  obtain ⟨sp,pp,_⟩ := role_words roles p
  obtain ⟨si,pi,par⟩ := role_words roles i
  refine ⟨(f.afterScan v).frame roles (mem.mono ?_),
    sp.trans ((identity_state kept).trans v.caller),pp.trans (identity_pid kept),
    si.trans zombie,pi.trans identityAt.2.1,par.trans ?_,?_⟩
  · exact fun q h => Workspace.input (SlotModel.LoaderBoundary.nextPid.2.2 q h.1 h.2)
  · have last : parent (result m i 9) i = parent (scan i 16 m) i := by
      dsimp only [result,finish]
      rw [finish_parent,ite_eq_right (v.parented f)]
      exact (parent_write (off := 688) _ i i 3#32 (by decide) (.inr (.inl (by decide)))).trans
        (parent_write (off := 720) (scan i 16 m) i i 9#32 (by decide) (.inr (.inr (by decide))))
    rcases scan_parent m i i 16 with zero | same
    · exact (v.parented f zero).elim
    · exact last.trans (same.trans v.parent)
  · refine (mem.load (n := 32) ?_).trans (result_code m i 9)
    unfold Inside
    rw [Direct.ProcessRun.field_nat i (by decide)]
    exact ⟨by omega,by omega,fun _ _ _ => Workspace.input (.inl (by omega))⟩

end Kernel.Proofs.Direct.SlotModel.Kill
