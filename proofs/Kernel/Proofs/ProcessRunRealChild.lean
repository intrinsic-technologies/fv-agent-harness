import Kernel.Proofs.ProcessRunAdvance
import Kernel.Proofs.ProcessRunSelected

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.ProcessRun
open Direct.Schedule (procTF procTF_nat cell)
open Direct.UserImage (acceptable noMem)
open Kernel.Proofs.Direct.SlotModel.SysTransition (raxCell)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable {m n a z : Ram} {p c : Fin 16} {w : InitialWorld} {rs : Regs} {x y : View}

theorem source_tf (f : Frame (sourceArea p) m a) :
    Frame (Window (procTF p).toNat 176) m a := by
  refine f.mono ?_
  intro q hp
  have inp : Inputs q := .inl ((Direct.Schedule.procTF_inside p).2.2 q hp.1 hp.2)
  unfold Window at hp
  rw [procTF_nat] at hp
  unfold sourceArea Direct.Schedule.OutsideSave FxState.Save.region Window
  rw [FxState.slot_nat]
  exact ⟨⟨inp,by omega⟩,by omega⟩

theorem NewChild.actual (h : NewChild a p c z) (pre : Frame (sourceArea p) m a)
    (post : Frame Inputs z n) : NewChild m p c n := by
  have rd (off : Nat) (hi : off + 4 ≤ 912) :
      memLoad n (fieldAddr c off) 32 = memLoad z (fieldAddr c off) 32 :=
    post.load (proc_input c hi)
  have id := (rd 692 (by decide)).trans h.id
  have count : Frame (Window 0x20d1f4 4) z n := by
    apply post.mono
    intro q hq
    have addr : inData q := by unfold Window at hq; unfold inData; omega
    exact .inr (.inr (.inl addr))
  have tf := (Direct.Schedule.procTF_inside c).mono (Q := Inputs) fun _ hp => .inl hp
  refine ⟨h.big,(rd 688 (by decide)).trans h.state,id.trans ?_,fun bad => h.nonzero
    ((rd 692 (by decide)).symm.trans bad),(rd 696 (by decide)).trans (h.ppid.trans ?_),
    (rd 700 (by decide)).trans h.uid,(rd 704 (by decide)).trans h.net,
    (rd 708 (by decide)).trans h.fs,(rd 712 (by decide)).trans h.fork,
    (post.load (n := 32) ((Schedule.mode_inside c).mono fun _ hp => hp.input)).trans h.mode,
    h.valid.frame (post.mono fun _ hp => .inl (FxState.Save.region_workspace c hp)),
    h.zero.frame post (tf.sub 112 8 (by decide)).byte,?_,h.counter.frame count⟩
  · exact (source_counter pre).load ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩
  · exact (source_roles pre).load (role_inside p (by decide) (by decide))
  · intro j hj ne
    have old : memLoad a (cell (procTF p) j) 64 = memLoad m (cell (procTF p) j) 64 :=
      (source_tf pre).load ((trap_window p).sub (8*j) 8 (by omega))
    rw [← old]
    exact (h.words j hj ne).frame post (tf.sub (8*j) 8 (by omega)).byte

theorem ChildVM.actual (h : ChildVM a p c z) (pre : Frame (sourceArea p) m a)
    (post : Frame Inputs z n) : ChildVM m p c n := by
  have src (off : Nat) (lo : 728 ≤ off) (hi : off ≤ 760) :
      memLoad a (fieldAddr p off) 64 = memLoad m (fieldAddr p off) 64 := by
    apply (source_record pre).load
    unfold Inside Window
    rw [field_nat p (by omega)]
    exact ⟨by omega,by omega,fun _ _ _ => by constructor <;> omega⟩
  have dst (off : Nat) (hi : off + 8 ≤ 912) :
      memLoad n (fieldAddr c off) 64 = memLoad z (fieldAddr c off) 64 :=
    post.load (proc_input c hi)
  exact ⟨(dst 728 (by decide)).trans h.root,
    (dst 736 (by decide)).trans (h.fs.trans (src 736 (by decide) (by decide))),
    (dst 744 (by decide)).trans (h.start.trans (src 744 (by decide) (by decide))),
    (dst 752 (by decide)).trans (h.cur.trans (src 752 (by decide) (by decide))),
    (dst 760 (by decide)).trans (h.count.trans (source_mapped pre)),
    (dst 768 (by decide)).trans h.clear,
    (post.load (n := 32) (proc_input c (off := 724) (n := 4) (by decide))).trans (h.work.trans (source_cwd pre))⟩

structure CopyResult (p c : Fin 16) (m n : Ram) : Prop where
  values : InheritedBytes p c m n
  success : acceptable m p c → NewChild m p c n ∧ ChildVM m p c n ∧
    memLoad n (raxCell p) 64 = (memLoad n (fieldAddr c 692) 32).setWidth 64
  failure : ¬ acceptable m p c → memLoad n (raxCell p) 64 = noMem ∧ Frame RoleBytes m n

variable [Kernel.Proofs.NetworkConfig]

omit [Kernel.Proofs.NetworkConfig] in
theorem ForkLive.result (live : ForkLive w rs p c x y)
    (start : Frame (sourceArea p) m x.ram) (bytes : InheritedBytes p c m y.ram) :
    CopyResult p c m y.ram := by
  have branch := Direct.UserImage.acceptable_frame c (source_pages start) (source_mapped start)
  have copy : Frame awayCall x.ram (copyRam x.ram) := call_frame _ _
  have agree := (call_branch copy p c).trans branch
  refine ⟨bytes,?_,?_⟩
  · intro good
    have pid := (live.installed (agree.mpr good)).1
    obtain ⟨v,t,eq,out,mt,_⟩ := live
    have ready : acceptable v.ram p c := by rw [eq]; exact agree.mpr good
    have f : Frame (sourceArea p) m v.ram := by rw [eq]; exact start.trans (away_source p copy)
    exact ⟨(out.child ready).actual f mt.mem,(out.vm ready).actual f mt.mem,pid⟩
  · intro bad
    obtain ⟨ax,roles⟩ := live.denied fun ok => bad (agree.mp ok)
    exact ⟨ax,(source_roles start).trans roles⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun
