import Kernel.Proofs.FamilyForkTameEffects
import Kernel.Proofs.ProcessRunNewChild

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.NetRun (pidCounter pidOf)
open Kernel.Proofs.Direct.SlotModel.ForkTame (KAlloc KPublish)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {p c : Fin 16}
  {t n : Nat} {a d : PlatformState} {o : StepObs}
  {x y : View} {pid : BitVec 32} {Q : View → Prop}

omit [Kernel.Proofs.NetworkConfig] in
theorem heldPid (f : Frame (Window 0x20d1f4 4) a.cpu.external d.cpu.external) :
    pidCounter d = pidCounter a :=
  congrArg BitVec.toNat (f.load (n := 32) ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩)

omit [Kernel.Proofs.NetworkConfig] in
theorem matchedPid (h : Direct.Matches x (view a)) :
    pidCounter a = (memLoad x.ram 0x20d1f4 32).toNat :=
  congrArg BitVec.toNat (h.mem.load (n := 32) Direct.LoaderBoundary.counter)

omit [Kernel.Proofs.NetworkConfig] in
theorem matchedRoles (h : Direct.Matches x (view a)) : Frame RoleBytes x.ram a.cpu.external :=
  h.mem.mono fun _ u => .inl (role_workspace u)

omit [Kernel.Proofs.NetworkConfig] in
theorem matchedFree (h : Direct.Matches x (view a))
    (free : memLoad x.ram (fieldAddr c 688) 32 = 0) : field a c lm.procStateOff = 0 :=
  UInt32.toBitVec_inj.mp ((role_read (matchedRoles h) c (off := 688) (by decide) (by decide)).trans free)

omit [Kernel.Proofs.NetworkConfig] in
theorem incrementRam (h : AtIncrement c pid n Q x) (eq : y.ram = allocatedRam x.ram)
    (out : Direct.Matches y (view d)) :
    pidCounter d = pid.toNat + 1 ∧ field d c lm.procStateOff = 0 := by
  have fr : Frame RoleBytes x.ram y.ram := by rw [eq]; exact pid_roles _ _
  refine ⟨?_,matchedFree out ((fr.load (role_inside c (by decide) (by decide))).trans h.free)⟩
  rw [matchedPid out,eq,allocatedRam,read_back _ _ _ (by decide) (by decide),h.same,BitVec.toNat_add]
  have := h.bound
  simp only [BitVec.reduceToNat]
  omega

theorem finishIncrement (hw : valid w) (h : AtIncrement c pid n Q x)
    (log : ForkLog KAlloc w e sig p c t a d o)
    (src : Direct.Matches x (view a)) (eq : y.ram = allocatedRam x.ram)
    (ax : y.regs[0] = pid.setWidth 64) (out : Direct.Matches y (view d)) :
    FinishLog w e sig p c pid.toNat t a d o := by
  have roles := log.roles hw fun q role => by
    refine ⟨.inl (.inl (.inl role)),?_⟩
    rcases role with ⟨i,area⟩
    unfold Window at *
    omega
  have old : pidCounter a = pid.toNat := by rw [matchedPid src,h.same]
  have cap := h.bound
  refine ⟨log.mono fun _ u => ⟨u.1,u.2.2.2⟩,RoleStep.frame roles,
    .increment (.frame roles) (matchedFree src h.free)
      old (by omega) (by rw [old]; exact (incrementRam h eq out).1) ?_,
    fun _ => .inl (Kill.role_words roles c)⟩
  have regs : d.cpu.GPR = y.regs := out.regs
  rw [regs,ax]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat]

omit [Kernel.Proofs.NetworkConfig] in
theorem publicationEffect (h : AtPublish c pid Q x) (src : Direct.Matches x (view a))
    (out : Direct.Matches (publishedView c x) (view d)) :
    RoleStep a d ∧ ProcStore a d c 688 1#32 ∧ field a c lm.procStateOff = 0 ∧
      field d c lm.procStateOff = 1 ∧ Child d c ∧ pidOf d c = pid.toNat := by
  have prior := matchedRoles src
  have rev : Frame RoleBytes a.cpu.external x.ram := fun q u => (prior q u).symm
  have st : ProcStore a d c 688 1#32 :=
    (rev.storeBoth (fieldAddr c 688) 1#32).trans (matchedRoles out)
  obtain ⟨roles,after⟩ := h.prepared.publish prior st
  have free := matchedFree src h.prepared.free
  have child : Child d c := by
    rcases roles c (.inl after) with kept | born
    · exact (free_not_live free kept.1).elim
    · exact born.2.2
  refine ⟨roles,st,free,after,child,?_⟩
  have eq := (role_read (matchedRoles out) c (off := 692) (by decide) (by decide)).trans h.prepared.read_pid
  exact congrArg BitVec.toNat eq

omit [Kernel.Proofs.NetworkConfig] in
theorem publicationParent {rs : Regs} {z : View} (h : AtPublish c pid (ForkReply rs p c z) x)
    (ok : Direct.UserImage.acceptable (copyRam z.ram) p c) :
    Kill.parentWord (publishedView c x).ram c = Kill.pidWord (publishedView c x).ram p := by
  obtain ⟨u,⟨y,eq,reply⟩,ram⟩ := h.result
  rw [← ram]
  have peers := reply.other
  obtain ⟨v,post,branch⟩ := reply
  rcases branch with ⟨_,_,b,g,bp,r⟩ | ⟨bad,_⟩
  · have parent := (r.born post).ppid
    have keep : Kill.pidWord u.ram p = Kill.pidWord y.ram p := by
      refine (peers p r.diff).load ?_
      unfold Inside Window
      rw [field_nat p (by decide)]
      exact ⟨by omega,by omega,fun _ _ _ => by constructor <;> omega⟩
    have child : Kill.parentWord (answered p u) c = Kill.parentWord u.ram c := by
      refine (answer_peer p c r.diff u).load ?_
      unfold Inside Window
      rw [field_nat c (by decide)]
      exact ⟨by omega,by omega,fun _ _ _ => by constructor <;> omega⟩
    exact child.symm.trans (parent.trans keep.symm)
  · exact (bad (by rw [eq]; exact ok)).elim

theorem finishPublication (hw : valid w) (h : AtPublish c pid Q x)
    (count : (memLoad x.ram 0x20d1f4 32).toNat = pid.toNat + 1)
    (parent : Kill.parentWord (publishedView c x).ram c = Kill.pidWord (publishedView c x).ram p)
    (log : ForkLog (KPublish c) w e sig p c t a d o)
    (src : Direct.Matches x (view a)) (out : Direct.Matches (publishedView c x) (view d)) :
    FinishLog w e sig p c pid.toNat t a d o := by
  have fr := log.pidFrame hw fun q u => by
    refine ⟨.inl (.inr (.inl u)),?_⟩
    unfold ForkTame.stateWord Window
    unfold Window at u
    omega
  obtain ⟨role,st,free,after,child,eq⟩ := publicationEffect h src out
  have next := (heldPid fr).trans ((matchedPid src).trans count)
  have actual := matchedRoles out
  have pp := (Kill.role_words actual c).2.2.trans (parent.trans (Kill.role_words actual p).2.1.symm)
  have run : Kill.stateWord d.cpu.external c = 1 :=
    (Kill.role_words actual c).1.trans (publish_word c x.ram)
  have ident := (Kill.role_words actual c).2.1.trans h.prepared.read_pid
  exact ⟨log.mono (fun _ u => ⟨u.1,u.2.2.1⟩),role,
    .publish fr st free after child eq next,
    fun _ => .inr ⟨run,congrArg BitVec.toNat ident,pp,next⟩⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
