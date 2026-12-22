import Kernel.Proofs.ProcessRunForkReply
import Kernel.Proofs.UserImageRunStable

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun
open Direct.UserMap (layoutArea LayoutWords)
open Direct.UserRun (SlotBacked)
open Direct.LoaderBoundary (PidBound)
open Direct.FsRecovery (Bounded)
open Direct.Schedule (stackTF)
open Direct.UserImage (acceptable journal)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {rs : Regs} {p c : Fin 16} {m n : Ram} {x y z : View}

def awayCall (q : Addr) := ¬Window 0x123fee8 8 q

theorem call_frame (m : Ram) (v : Addr) :
    Frame awayCall m (memStore m 0x123fee8 v) :=
  Frame.afterWrite _ _ _ (Frame.refl _) (by decide) (fun _ hp lo hi => hp ⟨lo,hi⟩)

theorem call_roles (f : Frame awayCall m n) : Frame RoleBytes m n := by
  refine f.mono ?_
  rintro q ⟨i,h⟩
  unfold Window at h
  unfold awayCall Window
  omega

theorem call_layout (f : Frame awayCall m n) : Frame layoutArea m n := by
  refine f.mono ?_
  intro q h
  unfold layoutArea Window at h
  unfold awayCall Window
  omega

theorem call_tree (f : Frame awayCall m n) (h : UserState.Tree m p) :
    UserState.Tree n p := by
  apply h.frame
  refine f.mono ?_
  intro q hq
  have := UserState.pages_area p q hq
  unfold BootPT.area at this
  unfold awayCall Window
  omega

theorem call_backed (f : Frame awayCall m n) (h : SlotBacked m p) : SlotBacked n p := by
  apply h.frame
  refine f.mono ?_
  intro q hq
  have := UserState.slot_high (s := p) hq
  unfold awayCall Window
  omega

theorem call_valid (f : Frame awayCall m n) (h : FxState.ValidSlot m p) :
    FxState.ValidSlot n p := by
  apply h.frame
  refine f.mono ?_
  intro q hq
  unfold FxState.Save.region Window at hq
  rw [FxState.slot_nat] at hq
  unfold awayCall Window
  omega

theorem call_counter (f : Frame awayCall m n) : Frame (Window 0x20d1f4 4) m n := by
  refine f.mono ?_
  intro q h
  unfold Window at h
  unfold awayCall Window
  omega

theorem call_cwd (f : Frame awayCall m n) (i : Fin 16) : cwd n i = cwd m i := by
  apply f.load
  unfold Inside awayCall Window
  rw [field_nat i (by decide)]
  exact ⟨by omega,by omega,fun _ _ _ => by omega⟩

theorem call_fds (f : Frame awayCall m n) (i : Fin 16) : Frame (fdBytes i) m n := by
  refine f.mono ?_
  intro q h
  unfold fdBytes Window at h
  unfold awayCall Window
  omega

theorem call_space (f : Frame awayCall m n) (h : ¬pidFull m) : ¬pidFull n := by
  have rd : memLoad n 0x20d1f4 32 = memLoad m 0x20d1f4 32 :=
    (call_counter f).load ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩
  unfold pidFull
  rw [rd]
  exact h

structure CopySource (rs : Regs) (p c : Fin 16) (x : View) : Prop where
  pc : x.pc = 0x20148c
  sp : x.regs[4] = 0x123fef0
  regs : ForkLocals rs p c x.regs
  saved : ForkSaved rs x.ram
  pre : InheritSource x.ram p c
  valid : FxState.ValidSlot x.ram p
  pid : PidBound x.ram
  space : ¬pidFull x.ram
  fds : Bounded x.ram p
  small : (cwd x.ram p).toNat < 256
  layout : LayoutWords x.ram
  tree : UserState.Tree x.ram p
  target : UserState.Tree x.ram c
  parent : SlotBacked x.ram p
  child : SlotBacked x.ram c

def copyRam (m : Ram) := memStore m 0x123fee8 0x201497#64

theorem CopySource.enter (a : CopySource rs p c x) :
    Cert 3 x (fun y => ForkImageInput rs p c y ∧ y.ram = copyRam x.ram) := by
  apply (fork_image_call a.pc a.sp a.regs).weaken
  rintro y ⟨h,si⟩
  have f : Frame awayCall x.ram y.ram := by rw [h.ram]; exact call_frame _ _
  have call : Direct.UserImage.Caller p c y :=
    ⟨h.pc,h.sp,h.fetch,h.dst,si,a.pre.diff,a.layout.frame (call_layout f),
      call_tree f a.tree,call_tree f a.target,call_backed f a.parent,call_backed f a.child⟩
  exact ⟨⟨call,h.regs,h.saved a.saved,a.pre.frame (call_roles f),call_valid f a.valid,
    a.pid.frame (call_counter f),call_space f a.space,descriptors_stable (call_fds f p) a.fds,
    by rw [call_cwd f]; exact a.small⟩,h.ram⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun
