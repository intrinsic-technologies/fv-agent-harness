import Kernel.Proofs.FamilyForkTameAccess

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.ProcessRun
open Direct.UserImage (acceptable scratch counter_nat)
open Direct.FsRecovery (Bounded)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {p c i : Fin 16}
  {a d model : PlatformState} {rs : Regs} {m : Ram} {k l initial : Nat}

theorem tailFilter (diff : p ≠ c) (small : (cwd m p).toNat < 256)
    (bound : Bounded m p) (bp : Addr) :
    Frame (Window 0x62a9c0 22) m (tailRam m bp p c) := by
  have hi : (cwd (contextRam m p c) p).toNat < 256 := by rw [context_cwd]; exact small
  refine Frame.trans (m' := contextRam m p c) ((context_frame m p c).mono ?_)
    (Frame.trans (m' := filesRam m p c) ((cwd_frame c hi).mono ?_)
      (Frame.trans ((Direct.FsRecovery.Fork.output_frame diff (files_bound c small bound) bp).mono ?_)
        ((published_frame _ c).mono ?_)))
  · intro q hit
    unfold Window at hit
    unfold outsideContext Window
    constructor <;> omega
  · intro q hit
    unfold Window at hit
    unfold outsideCwd Window
    refine ⟨?_,?_,?_⟩ <;> omega
  · intro q hit
    unfold Window at hit
    exact ⟨Direct.FsRecovery.fixed_high c (by omega),.inl (by omega)⟩
  · intro q hit
    unfold Window at hit ⊢
    omega

variable [Kernel.Proofs.NetworkConfig]

omit [Kernel.Proofs.NetworkConfig] in
theorem chosenFilter (live : ForkLive w rs p c (view a) (view d)) :
    Frame (Window 0x62a9c0 22) a.cpu.external d.cpu.external := by
  obtain ⟨y,t,eq,⟨z,⟨x,post,branch⟩,_,reply⟩,mt,_⟩ := live
  have first : Frame (Window 0x62a9c0 22) a.cpu.external x.ram := by
    intro q hit
    unfold Window at hit
    have h := post.low (p := q) (by omega) (by unfold scratch Window; omega)
      (by unfold Window; rw [counter_nat]; omega)
    rw [eq] at h
    exact h.trans (call_frame _ _ q (by unfold awayCall Window; omega))
  have body : Frame (Window 0x62a9c0 22) x.ram z.ram := by
    rcases branch with ⟨_,_,v,u,bp,r⟩ | ⟨_,_,deny⟩
    · rw [r.done.ram]
      refine Frame.trans ((r.child.to_install r.root).mono ?_) (tailFilter r.diff r.small r.bound bp)
      intro q hit
      unfold Window at hit
      unfold beforeInstall Window
      refine ⟨?_,?_,?_⟩ <;> omega
    · rw [deny.ram]
      exact Frame.refl _
  have last : Frame (Window 0x62a9c0 22) t.ram d.cpu.external := by
    refine mt.mem.mono ?_
    intro q hit
    unfold Window at hit
    exact SlotModel.Workspace.input (.inl (by omega))
  refine Frame.trans ?_ last
  rw [reply]
  have ax := SysTransition.rax_nat p
  refine Frame.afterWrite _ _ _ (first.trans body) (by omega) ?_
  intro q hit lo hi
  unfold Window at hit
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem chosenEntries (live : ForkLive w rs p c (view a) (view d)) (i : Fin 16) (f : Fin 32) :
    (acceptable (copyRam a.cpu.external) p c →
      Direct.FsRecovery.entry d.cpu.external i f =
        if i = c then Direct.FsRecovery.inherited (Direct.FsRecovery.entry a.cpu.external p f)
        else Direct.FsRecovery.entry a.cpu.external i f) ∧
    (¬ acceptable (copyRam a.cpu.external) p c →
      Direct.FsRecovery.entry d.cpu.external i f = Direct.FsRecovery.entry a.cpu.external i f) := by
  obtain ⟨y,t,eq,⟨z,⟨x,post,branch⟩,_,reply⟩,mt,_⟩ := live
  have first (v : Fin 16) : Frame (fdBytes v) a.cpu.external x.ram := by
    have call : Frame awayCall a.cpu.external y.ram := by rw [eq]; exact call_frame _ _
    refine Frame.trans (call_fds call v) ?_
    intro q hit
    unfold fdBytes Window at hit
    apply post.low (p := q) (by omega) (by unfold scratch Window; omega)
    unfold Window
    rw [counter_nat]
    by_cases eq : v.val = c.val <;> omega
  have last : Frame (fdBytes i) z.ram d.cpu.external := by
    refine Frame.trans (m' := t.ram) ?_ (mt.mem.mono ?_)
    · rw [reply]
      have ax := SysTransition.rax_nat p
      refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
      intro q hit lo hi
      unfold fdBytes Window at hit
      by_cases eq : i.val = p.val <;> omega
    · intro q hit
      unfold fdBytes Window at hit
      exact SlotModel.Workspace.input (.inl (by omega))
  rw [same_entry last]
  rcases branch with ⟨ok,_,v,u,bp,r⟩ | ⟨bad,_,deny⟩
  · rw [eq] at ok
    have keep (j : Fin 16) := (first j).trans (install_fds (r.child.to_install r.root) j)
    refine ⟨fun _ => ?_,fun no => (no ok).elim⟩
    rw [r.done.ram,tail_entries r.diff r.small r.bound bp,same_entry (keep p),same_entry (keep i)]
  · rw [eq] at bad
    refine ⟨fun ok => (bad ok).elim,fun _ => ?_⟩
    rw [deny.ram,same_entry (first i)]

theorem chosenOtherState (hw : valid w) (ne : i ≠ c)
    (path : Span e sig (SuccessTameTick w e sig model p c initial) k a l d) :
    Kill.stateWord d.cpu.external i = Kill.stateWord a.cpu.external i :=
  path.fold (fun _ x => Kill.stateWord x.cpu.external i = Kill.stateWord a.cpu.external i)
    rfl fun _ _ _ _ prev _ h => (h.otherWords hw ne).1.trans prev

theorem chosenDormant (hw : valid w)
    (path : Span e sig (SuccessTameTick w e sig model p c initial) k a l d)
    (live : ForkLive w rs p c (view a) (view d))
    (dead : Kill.stateWord d.cpu.external i = 0 ∨ Kill.stateWord d.cpu.external i = 3) :
    Kill.stateWord d.cpu.external i = Kill.stateWord a.cpu.external i ∧
    ∀ f, Direct.FsRecovery.entry d.cpu.external i f = Direct.FsRecovery.entry a.cpu.external i f := by
  by_cases ok : acceptable (copyRam a.cpu.external) p c
  · have ne : i ≠ c := by
      intro same
      subst i
      have run : Kill.stateWord d.cpu.external c = 1 := (live.installed ok).2.1
      rw [run] at dead
      exact absurd dead (by decide)
    exact ⟨chosenOtherState hw ne path,fun f => ((chosenEntries live i f).1 ok).trans (ite_eq_right ne)⟩
  exact ⟨(Kill.role_words (live.denied ok).2 i).1,fun f => (chosenEntries live i f).2 ok⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
