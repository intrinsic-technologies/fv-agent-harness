import Kernel.Proofs.ProcessRunNewChild

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun
open Direct.UserAlloc (brkStart brkCur BrkBounds)
open Direct.UserImage (Post acceptable mapped noMem)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {rs : Regs} {p c : Fin 16} {m n : Ram} {a x y z t : View} {bp : Addr}

structure ChildVM (m : Ram) (p c : Fin 16) (n : Ram) : Prop where
  root : memLoad n (fieldAddr c 728) 64 = c6iMetalLayout.slotPml4 c
  fs : memLoad n (fieldAddr c 736) 64 = memLoad m (fieldAddr p 736) 64
  start : brkStart n c = brkStart m p
  cur : brkCur n c = brkCur m p
  count : mapped n c = mapped m p
  clear : memLoad n (fieldAddr c 768) 64 = 0
  work : cwd n c = cwd m p

theorem install_word (f : Frame (beforeInstall c) m n) (i : Fin 16) (k : Nat)
    (lo : 728 ≤ k) (hi : k ≤ 768) : memLoad n (fieldAddr i k) 64 = memLoad m (fieldAddr i k) 64 := by
  apply f.load
  unfold Inside beforeInstall Window
  rw [field_nat i (by omega)]
  refine ⟨by omega,by omega,?_⟩
  intro q l u
  by_cases same : i.val = c.val <;> refine ⟨?_,?_,?_⟩ <;> omega

theorem ForkStages.source_word (r : ForkStages rs p c x y z bp t) (post : Post p c a x)
    (k : Nat) (lo : 728 ≤ k) (hi : k ≤ 768) :
    memLoad z.ram (fieldAddr p k) 64 = memLoad a.ram (fieldAddr p k) 64 := by
  refine (install_word (r.child.to_install r.root) p k lo hi).trans ?_
  apply (post.other_proc r.diff).load
  unfold Inside Window
  rw [field_nat p (by omega)]
  exact ⟨by omega,by omega,fun _ _ _ => by constructor <;> omega⟩

theorem ForkStages.context (r : ForkStages rs p c x y z bp t) :
    ContextWords z.ram p c (answered p t) := by
  have h : ContextWords z.ram p c t.ram := by
    rw [r.done.ram]
    exact tail_context r.diff r.small r.bound bp
  refine h.frame ((answer_peer p c r.diff t).mono ?_)
  intro q hq
  unfold Window at *
  omega

theorem ForkStages.directory (r : ForkStages rs p c x y z bp t) (post : Post p c a x) :
    cwd (answered p t) c = cwd a.ram p := by
  have eq : cwd (answered p t) c = cwd t.ram c := by
    apply (answer_peer p c r.diff t).load
    unfold Inside Window
    rw [field_nat c (by decide)]
    exact ⟨by omega,by omega,fun _ _ _ => by constructor <;> omega⟩
  rw [eq,r.done.ram,tail_cwd r.diff r.small r.bound,ite_eq_left rfl,
    install_cwd (r.child.to_install r.root) p,image_cwd post r.diff]

theorem ForkStages.vm (r : ForkStages rs p c x y z bp t) (post : Post p c a x)
    (ok : acceptable a.ram p c) : ChildVM a.ram p c (answered p t) := by
  have ctx := r.context
  refine ⟨ctx.root,ctx.fs.trans (r.source_word post _ (by decide) (by decide)),
    ctx.start.trans (r.source_word post 744 (by decide) (by decide)),
    ctx.cur.trans (r.source_word post 752 (by decide) (by decide)),?_,ctx.clear,r.directory post⟩
  exact ctx.pages.trans ((install_word (r.child.to_install r.root) c 760 (by decide) (by decide)).trans
    (post.success ok).2.1.read)

theorem ForkScheduled.vm (h : ForkScheduled rs p c x t) (ok : acceptable x.ram p c) :
    ChildVM x.ram p c t.ram := by
  obtain ⟨z,⟨u,post,path⟩,_,mem⟩ := h
  rw [mem]
  rcases path with ⟨_,_,v,w,bp,r⟩ | ⟨bad,_⟩
  · exact r.vm post ok
  · exact (bad ok).elim

theorem ForkScheduled.pid (h : ForkScheduled rs p c x t) (ok : acceptable x.ram p c) :
    memLoad t.ram (SysTransition.raxCell p) 64 = (memLoad t.ram (fieldAddr c 692) 32).setWidth 64 := by
  rw [(h.child ok).id]
  obtain ⟨z,⟨u,post,path⟩,_,mem⟩ := h
  rw [mem,word64_at]
  rcases path with ⟨_,_,done⟩ | ⟨bad,_⟩
  · rw [done.returned.ax,image_pid post]
  · exact (bad ok).elim

theorem ForkScheduled.no_memory (h : ForkScheduled rs p c x t) (bad : ¬acceptable x.ram p c) :
    memLoad t.ram (SysTransition.raxCell p) 64 = noMem ∧ Frame RoleBytes x.ram t.ram := by
  obtain ⟨z,⟨u,post,path⟩,_,mem⟩ := h
  rw [mem,word64_at]
  rcases path with ⟨ok,_⟩ | ⟨_,_,r⟩
  · exact (bad ok).elim
  refine ⟨r.ax,Frame.trans (m' := z.ram) ?_ ?_⟩
  · rw [r.ram]
    exact post.roles
  · have addr := SysTransition.rax_nat p
    refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
    rintro q ⟨i,hi⟩ lo up
    unfold Window at hi
    by_cases eq : p.val = i.val <;> omega

end Kernel.Proofs.Direct.SlotModel.ProcessRun
