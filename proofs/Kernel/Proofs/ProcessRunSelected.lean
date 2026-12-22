import Kernel.Proofs.ProcessRunLive
import Kernel.Proofs.UserImageRunActual
import Kernel.Proofs.SlotModelSelected

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open Kernel.Proofs.Direct.ProcessRun
open Direct.Schedule (stackTF)
open Direct.UserImage (journal acceptable reads_frame mapped)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
variable {b d : PlatformState} {rs : Regs} {p c i : Fin 16} {x z : View} {m n : Ram}

omit [Kernel.Proofs.NetworkConfig] in
theorem call_reads (f : Frame awayCall m n) (i : Fin 16) : Frame (UserState.Reads i) m n := by
  refine f.mono ?_
  intro q hq
  have := hq.bounds
  unfold awayCall Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem call_image (f : Frame awayCall m n) (old : UserState.Image m) : UserState.Image n := by
  apply old.frame
  refine f.mono ?_
  intro q hq
  unfold UserState.Protected BootPT.area Descriptors.Area at hq
  unfold awayCall Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem call_branch (f : Frame awayCall m n) (p c : Fin 16) :
    acceptable n p c ↔ acceptable m p c := by
  apply Direct.UserImage.acceptable_frame
  · refine f.mono ?_
    intro q hq
    have := UserState.pages_area p q hq
    unfold BootPT.area at this
    unfold awayCall Window
    omega
  · apply f.load
    unfold Inside awayCall Window
    rw [Direct.UserImage.counter_nat]
    exact ⟨by omega,by omega,fun _ _ _ => by omega⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ForkLive.peer (h : ForkLive w rs p c x z) (hw : valid w) (ne : i ≠ c) :
    Frame (UserState.Reads i) x.ram z.ram := by
  obtain ⟨y,t,eq,r,_,stable⟩ := h
  have f : Frame awayCall x.ram y.ram := by rw [eq]; exact call_frame _ _
  exact ((call_reads f i).trans (r.peer ne)).trans (reads_frame hw stable i)

omit [Kernel.Proofs.NetworkConfig] in
theorem ForkLive.image (h : ForkLive w rs p c x z) (hw : valid w) (ne : p ≠ c)
    (old : UserState.Image x.ram) : UserState.Image z.ram := by
  obtain ⟨y,t,eq,r,_,stable⟩ := h
  have f : Frame awayCall x.ram y.ram := by rw [eq]; exact call_frame _ _
  exact (r.image ne (call_image f old)).frame (Direct.UserImage.protected_frame hw stable)

omit [Kernel.Proofs.NetworkConfig] in
theorem ForkLive.values (h : ForkLive w rs p c x z) (hw : valid w) (ne : p ≠ c)
    (old : UserState.Image x.ram) (i : Fin 16) (v : Nat) (u : UInt8) :
    userMappedByte z.ram v u i ↔
      (i = c ∧ acceptable x.ram p c ∧ userMappedByte x.ram v u p) ∨
      (¬(i = c ∧ acceptable x.ram p c) ∧ userMappedByte x.ram v u i) := by
  obtain ⟨y,t,eq,r,_,stable⟩ := h
  have f : Frame awayCall x.ram y.ram := by rw [eq]; exact call_frame _ _
  have im := call_image f old
  have same (j : Fin 16) : userMappedByte y.ram v u j ↔ userMappedByte x.ram v u j :=
    (old.focus j).value_frame (call_reads f j)
  refine (((r.image ne im).focus i).value_frame (reads_frame hw stable i)).trans ?_
  rw [r.values ne im i v u,call_branch f p c,same p,same i]

theorem ForkLive.selected (h : ForkLive w rs p c (view b) (view d)) (ne : p ≠ c)
    (sel : Selected w e p b) (ready : Ready w e d) (state : KernelState d)
    (kept : Kept b d) (data : DataKept b d) (back : Direct.HighCert.Backing b.cpu.external d.cpu.external) :
    Selected w e p d := by
  have mem := sel.memory
  have desc : Frame (DescriptorTables c6iMetalLayout).contains b.cpu.external d.cpu.external :=
    (h.peer sel.ready.world ne).mono fun _ hp => .inr (.inr hp)
  exact ⟨ready,state,sel.system.transfer kept.regs,h.image sel.ready.world ne sel.image,
    kept.root.trans sel.root,⟨mem.holes.slot kept.tables,mem.installed.frame desc,
      fun q hq => back q (mem.trap q hq),ready.backed,fun i q hq => back q (mem.slots i q hq)⟩,
    by rw [data.debugctl]; exact sel.off⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun
