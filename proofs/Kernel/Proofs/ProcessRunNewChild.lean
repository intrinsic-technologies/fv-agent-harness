import Kernel.Proofs.ProcessRunIsolation

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun Kernel.Proofs.Direct.Schedule
open Direct.LoaderBoundary (PidBound)
open Direct.UserImage (Post acceptable)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {rs : Regs} {p c : Fin 16} {m n : Ram} {a x y z t : View} {bp : Addr}

def answered (p : Fin 16) (t : View) := memStore t.ram (SysTransition.raxCell p) t.regs[0]

theorem answer_peer (p c : Fin 16) (ne : p ≠ c) (t : View) :
    Frame (Window (0x20d210 + 912*c.val) 912) t.ram (answered p t) := by
  have addr := SysTransition.rax_nat p
  have diff : p.val ≠ c.val := fun eq => ne (Fin.ext eq)
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
  intro q h lo hi
  unfold Window at h
  omega

theorem ForkStages.retained (r : ForkStages rs p c x y z bp t) :
    Frame (keptRecord c c) z.ram (answered p t) := by
  refine Frame.trans (m' := t.ram) ?_ ((answer_peer p c r.diff t).mono ?_)
  · rw [r.done.ram]
    exact tail_record r.diff r.small r.bound bp c
  · intro q h
    have := h.1.1
    unfold Window at this ⊢
    omega

theorem ForkStages.pidBound (r : ForkStages rs p c x y z bp t) : PidBound (answered p t) := by
  apply r.child.bound.frame
  have addr := SysTransition.rax_nat p
  refine Frame.trans (m' := z.ram) (r.root.frame.mono ?_) (Frame.trans (m' := t.ram) ?_ ?_)
  · intro q h
    unfold Window at h
    unfold outsideRoot Window
    constructor <;> omega
  · rw [r.done.ram]
    exact tail_counter r.diff r.small r.bound bp
  · refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
    intro q h lo hi
    unfold Window at h
    omega

theorem ForkStages.mode (r : ForkStages rs p c x y z bp t) :
    memLoad (answered p t) (Schedule.modeAddr c) 32 = 0 := by
  refine (r.retained.load ?_).trans ?_
  · unfold Inside keptRecord afterPublish Window
    rw [Schedule.mode_nat]
    exact ⟨by omega,by omega,fun _ _ _ => by refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩ <;> omega⟩
  · rw [r.root.ram]
    exact root_mode _ _ _

theorem ForkStages.ready (r : ForkStages rs p c x y z bp t) :
    memLoad (answered p t) (fieldAddr c 688) 32 = 1 := by
  refine ((answer_peer p c r.diff t).load ?_).trans ?_
  · unfold Inside Window
    rw [field_nat c (by decide)]
    exact ⟨by omega,by omega,fun _ _ _ => by constructor <;> omega⟩
  · rw [r.done.ram]
    exact publish_word _ _

theorem ForkStages.identity (r : ForkStages rs p c x y z bp t) (k : Nat)
    (lo : 692 ≤ k) (hi : k ≤ 712) :
    memLoad (answered p t) (fieldAddr c k) 32 = memLoad y.ram (fieldAddr c k) 32 := by
  refine (r.retained.load ?_).trans (r.root.roles.load (role_inside c (by omega) hi))
  unfold Inside keptRecord afterPublish Window
  rw [field_nat c (by omega)]
  exact ⟨by omega,by omega,fun _ _ _ => by refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩ <;> omega⟩

theorem ForkStages.saved (r : ForkStages rs p c x y z bp t) :
    Frame (Window (0x20d210 + 912*c.val) 688) y.ram (answered p t) := by
  refine Frame.trans (r.root.frame.mono ?_) (r.retained.mono ?_)
  · intro q h
    unfold Window at h
    unfold outsideRoot Window
    constructor <;> omega
  · intro q h
    unfold Window at h
    unfold keptRecord afterPublish Window
    refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩ <;> omega

theorem ForkStages.fx (r : ForkStages rs p c x y z bp t) : FxState.ValidSlot (answered p t) c := by
  apply r.child.valid.frame
  refine r.saved.mono ?_
  intro q h
  unfold FxState.Save.region Window at h
  rw [FxState.slot_nat] at h
  unfold Window
  omega

theorem ForkStages.trap (r : ForkStages rs p c x y z bp t) :
    Frame (Window (procTF c).toNat 176) y.ram (answered p t) := by
  refine r.saved.mono ?_
  intro q h
  unfold Window at h
  rw [procTF_nat] at h
  unfold Window
  omega

theorem trap_window (i : Fin 16) : Inside (Window (procTF i).toNat 176) (procTF i) 176 :=
  ⟨(Schedule.procTF_inside i).1,(Schedule.procTF_inside i).2.1,fun _ l u => ⟨l,u⟩⟩

structure NewChild (m : Ram) (p c : Fin 16) (n : Ram) : Prop where
  big : 3 ≤ c.val
  state : memLoad n (fieldAddr c 688) 32 = 1
  id : memLoad n (fieldAddr c 692) 32 = memLoad m 0x20d1f4 32
  nonzero : memLoad n (fieldAddr c 692) 32 ≠ 0
  ppid : memLoad n (fieldAddr c 696) 32 = memLoad m (fieldAddr p 692) 32
  uid : memLoad n (fieldAddr c 700) 32 = 2
  net : memLoad n (fieldAddr c 704) 32 = 0
  fs : memLoad n (fieldAddr c 708) 32 = 1
  fork : memLoad n (fieldAddr c 712) 32 = 1
  mode : memLoad n (Schedule.modeAddr c) 32 = 0
  valid : FxState.ValidSlot n c
  zero : WordAt n (procTF c + 112) 0
  words : ∀ j, j < 22 → j ≠ 14 → WordAt n (cell (procTF c) j)
    (memLoad m (cell (procTF p) j) 64)
  counter : PidBound n

theorem ForkStages.born (r : ForkStages rs p c x y z bp t) (post : Post p c a x) :
    NewChild a.ram p c (answered p t) := by
  have prep := r.child.prepared
  have pid := (r.identity 692 (by decide) (by decide)).trans prep.id
  have parentTF : Frame (Window (procTF p).toNat 176) a.ram x.ram := by
    refine (post.other_proc r.diff).mono ?_
    intro q h
    unfold Window at h
    rw [procTF_nat] at h
    unfold Window
    omega
  refine ⟨prep.big,r.ready,pid.trans (image_pid post),fun bad => prep.nonzero (pid.symm.trans bad),
    (r.identity 696 (by decide) (by decide)).trans (r.child.ppid.trans ?_),
    (r.identity 700 (by decide) (by decide)).trans prep.uid,
    (r.identity 704 (by decide) (by decide)).trans prep.net,
    (r.identity 708 (by decide) (by decide)).trans prep.fs,
    (r.identity 712 (by decide) (by decide)).trans prep.fork,r.mode,r.fx,
    r.child.zero.frame r.trap ((trap_window c).sub 112 8 (by decide)).byte,?_,r.pidBound⟩
  · exact post.roles.load (role_inside p (by decide) (by decide))
  · intro j hj ne
    have old : memLoad x.ram (cell (procTF p) j) 64 = memLoad a.ram (cell (procTF p) j) 64 :=
      parentTF.load ((trap_window p).sub (8*j) 8 (by omega))
    rw [← old]
    exact (r.child.words j hj ne).frame r.trap ((trap_window c).sub (8*j) 8 (by omega)).byte

theorem ForkScheduled.child (h : ForkScheduled rs p c x t) (ok : acceptable x.ram p c) :
    NewChild x.ram p c t.ram := by
  obtain ⟨z,⟨u,post,path⟩,_,mem⟩ := h
  rw [mem]
  rcases path with ⟨_,_,v,w,bp,r⟩ | ⟨bad,_⟩
  · exact r.born post
  · exact (bad ok).elim

end Kernel.Proofs.Direct.SlotModel.ProcessRun
