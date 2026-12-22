import Kernel.Proofs.RoleLoaderFx

namespace Kernel.Proofs.Direct.RoleLoader
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def BeforeRef (r : Role) (p : Addr) := InitKeep r p ∧ ¬ Window 0x20d1f4 4 p

def AfterInit (r : Role) (p : Addr) := BeforeRef r p ∧ ¬ Window 0x222b00 4 p

structure Initialized (w : InitialWorld) (r : Role) (x y : View) : Prop where
  pc : y.pc = 0x2081b5
  sp : y.regs[4] = 0x123ffa0
  regs : ImageRegs w r y
  fx : Fx y.ram (proc r.slot)
  root : memLoad y.ram (proc r.slot + 728) 64 = c6iMetalLayout.slotPml4 r.slot
  cwd : memLoad y.ram (proc r.slot + 724) 32 = 0
  loading : Registry.Loading (r.slot.val+1) y.ram
  refs : ∃ m, Frame (BeforeRef r) x.ram m ∧ Frame (InitKeep r) (rootRef m) y.ram

variable {r : Role} {x y z t u v a : View} {w : InitialWorld} {p : Addr} {m : Ram}

theorem InitKeep.root (h : InitKeep r p) : RootKeep r p := by
  unfold InitKeep Window at h
  unfold RootKeep Window
  omega

theorem Publication.before (pub : Publication r y z) (cl : Cleared r x y) :
    Frame (BeforeRef r) x.ram z.ram := by
  refine (cl.frame.mono (fun _ hp => hp.1)).trans (pub.frame.mono ?_)
  intro p hp
  refine ⟨hp.2,?_⟩
  have := hp.1.1
  unfold Window at this ⊢
  omega

theorem Publication.layout (pub : Publication r y z) (cl : Cleared r x y)
    (layout : UserMap.LayoutWords x.ram) : UserMap.LayoutWords z.ram := by
  refine layout.frame ((pub.before cl).mono ?_)
  intro p hp
  have := proc_nat r.slot
  unfold UserMap.layoutArea Window at hp
  unfold BeforeRef InitKeep Window
  omega

theorem FxArgs.words (arg : FxArgs r t u) (rt : Rooted r z t)
    (pub : Publication r y z) (cl : Cleared r x y) :
    UserCopy.Words 0x123ff68 0x2081b5 x u.ram := by
  refine cl.words.frame init_area ((pub.frame.mono ?_).trans
    ((rt.frame.mono ?_).trans (arg.frame.mono ?_)))
  all_goals
    intro p hp
    have := proc_nat r.slot
    unfold Window at hp
    simp only [BitVec.reduceToNat] at hp
    first | unfold Registry.outsideFields | unfold RootKeep | skip
    unfold Window
    omega

theorem FxArgs.code [Kernel.Proofs.NetworkConfig] (arg : FxArgs r t u) (rt : Rooted r z t)
    (pub : Publication r y z) (cl : Cleared r x y) (code : Immutable x.ram) :
    Immutable u.ram := by
  refine code.frame (((pub.before cl).mono ?_).trans
    ((rt.frame.mono ?_).trans (arg.frame.mono ?_)))
  all_goals
    intro p hp
    have := proc_nat r.slot
    unfold imm inRO inText at hp
    first | unfold BeforeRef InitKeep | unfold RootKeep | skip
    unfold Window
    omega

theorem FxReturn.cwd (out : FxReturn w r u v) (arg : FxArgs r t u) :
    memLoad v.ram (proc r.slot + 724) 32 = 0 := by
  have := proc_nat r.slot
  have addr : (proc r.slot + 724).toNat = (proc r.slot).toNat + 724 := addr_sum _ 724 (by omega)
  refine (out.frame.load ?_).trans ?_
  · refine ⟨by omega,by omega,?_⟩
    intro p lo hi
    unfold PrepCopy.outside Window
    simp only [BitVec.reduceToNat]
    omega
  · rw [arg.mem]
    exact read_back _ _ _ (by decide) (by decide)

theorem FxReturn.refs (out : FxReturn w r u v) (arg : FxArgs r t u) (rt : Rooted r z t)
    (pub : Publication r y z) (cl : Cleared r x y) :
    ∃ m, Frame (BeforeRef r) x.ram m ∧ Frame (InitKeep r) (rootRef m) v.ram := by
  refine ⟨t.ram,(pub.before cl).trans (rt.frame.mono fun _ hp => hp.1.root),
    (arg.cwdFrame.mono ?_).trans (out.frame.mono ?_)⟩
  · intro p hp
    unfold InitKeep Window at hp
    unfold Window
    omega
  · intro p hp
    unfold InitKeep Window at hp
    unfold PrepCopy.outside Window
    simp only [BitVec.reduceToNat]
    omega

theorem loading_apart (i : Fin 16) (hp : Registry.loadingBytes p) :
    ¬ Window (proc i).toNat 512 p ∧ ¬ Window ((proc i).toNat+724) 12 p := by
  rw [proc_nat]
  unfold Window
  rcases hp with ⟨j,h⟩ | file | h
  · unfold Window at h
    by_cases lt : j.val < i.val <;> omega
  · have h := (Registry.outsideFields.file i file).2
    rw [proc_nat] at h
    unfold Window at h
    omega
  · unfold Window at h
    omega

theorem FxReturn.loading (out : FxReturn w r u v) (arg : FxArgs r t u) (rt : Rooted r z t)
    (old : Registry.Loading (r.slot.val+1) z.ram) : Registry.Loading (r.slot.val+1) v.ram := by
  refine old.frame ((rt.frame.mono ?_).trans ((arg.frame.mono ?_).trans (out.frame.mono ?_)))
  all_goals
    intro p hp
    have := Registry.loading_bounds hp
    have apart := loading_apart r.slot hp
    unfold Window at apart
    first | unfold RootKeep | unfold PrepCopy.outside | skip
    unfold Window
    try simp only [BitVec.reduceToNat]
    omega

theorem init_finish [Kernel.Proofs.NetworkConfig] (call : InitCall w r a x) (cl : Cleared r x y) (pub : Publication r y z)
    (layout : UserMap.LayoutWords x.ram) (code : Immutable x.ram)
    (loading : Registry.Loading r.slot.val x.ram) : Cert 2591 z (Initialized w r x) := by
  refine (install_root pub.pc pub.sp pub.regs (pub.layout cl layout)).bind
    (m := 2582) fun t rt => ?_
  refine (prepare_fx rt).bind (m := 2576) fun u arg => ?_
  apply (init_copy arg call.regs (arg.words rt pub cl) (arg.code rt pub cl code)).weaken
  intro v out
  exact ⟨out.pc,out.sp,out.regs,out.fx,out.root arg rt.root,out.cwd arg,
    out.loading arg rt (pub.loading cl loading),out.refs arg rt pub cl⟩

theorem proc_init_boot [Kernel.Proofs.NetworkConfig] (call : InitCall w r a x) (layout : UserMap.LayoutWords x.ram)
    (code : Immutable x.ram) (loading : Registry.Loading r.slot.val x.ram) :
    LoaderBoundary.Cert 6279 x (Initialized w r x) := by
  refine (LoaderBoundary.Cert.ofDirect (clear_record call)).bind (k := 2602) fun y cl => ?_
  refine (publish cl).bind (k := 2591) fun z pub => ?_
  exact LoaderBoundary.Cert.ofDirect (init_finish call cl pub layout code loading)

theorem Initialized.frame (h : Initialized w r x y) : Frame (AfterInit r) x.ram y.ram := by
  obtain ⟨m,before,after⟩ := h.refs
  refine ((before.mono (fun _ hp => hp.1)).trans ?_).trans (after.mono fun _ hp => hp.1.1)
  unfold rootRef
  exact Frame.afterWrite _ _ _ (Frame.refl _) (by decide) (fun _ hp lo hi => hp.2 ⟨lo,hi⟩)

theorem Initialized.words (h : Initialized w r x y) (call : InitCall w r a x) :
    SpillWords a r.next y.ram := by
  refine call.words.frame (h.frame.mono ?_)
  intro p hp
  have := proc_nat r.slot
  unfold Window at hp
  unfold AfterInit BeforeRef InitKeep Window
  omega

theorem Initialized.image (h : Initialized w r x y) {s : Role} (img : Image w s x.ram) :
    Image w s y.ram := by
  refine img.frame (h.frame.mono ?_)
  intro p hp
  have := proc_nat r.slot
  have reg := region_area s p hp
  unfold Area at reg
  unfold AfterInit BeforeRef InitKeep Window
  omega

end Kernel.Proofs.Direct.RoleLoader
