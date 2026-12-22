import Kernel.Proofs.FamilyExecCommitAdvance
import Kernel.Proofs.HighCertSelected
import Kernel.Proofs.RoleLoaderMapState
import Kernel.Proofs.RoleLoaderMapCalls

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.FsRun (TableBytes)
open Kernel.Proofs.Direct.SlotModel.Selected (InodeLoadPost)
open Direct.ProcRecovery.Load (outside)
open Direct.RoleLoader (StackInput StackRegs StackPages)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b d f : PlatformState} {k j n l t : Nat} {ip p : Addr} {x y z : View}

omit [Kernel.Proofs.NetworkConfig] in
theorem execElfTable (hp : TableBytes p) (i : Fin 16) : outside i 0x123fe40 p := by
  have := hp.records.2
  have := hp.away i
  have := (BootPT.slot_bounds i).1
  have base : 47 * 2^30 ≤ (c6iMetalLayout.slotBase i).toNat := (c6iMetalLayout_slotBounds i).1
  unfold outside Direct.ProcRecovery.Load.entries Direct.ProcRecovery.Load.data Window
  rw [Direct.UserMap.count_nat]
  simp only [BitVec.reduceToNat]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem execElfCommitBytes (hp : ExecCommitBytes p) (i : Fin 16) : outside i 0x123fe40 p := by
  have := (BootPT.slot_bounds i).1
  have base : 47 * 2^30 ≤ (c6iMetalLayout.slotBase i).toNat := (c6iMetalLayout_slotBounds i).1
  unfold ExecCommitBytes Direct.ProcRecovery.scratch Window at hp
  unfold outside Direct.ProcRecovery.Load.entries Direct.ProcRecovery.Load.data Window
  rw [Direct.UserMap.count_nat]
  simp only [BitVec.reduceToNat]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem execElfFrame (post : InodeLoadPost i 0x123fea8 x z) :
    Frame (outside i 0x123fe40) x.ram z.ram :=
  post.elim (fun h => h.frame) fun h => h.frame

theorem execElfImage (post : InodeLoadPost i 0x123fea8 x z) (mt : Matches z (view f))
    (ready : Ready w e f) (im : Direct.UserState.Image x.ram) :
    Direct.UserState.Image f.cpu.external := by
  have img : Direct.UserState.Image z.ram :=
    post.elim (fun h => h.image im) fun h => h.image im
  have tbl : Frame BootPT.area z.ram f.cpu.external := mt.mem.mono fun _ => Direct.Inputs.tables
  exact ⟨img.boot.frame tbl,img.devices.frame tbl,
    fun q => (img.slots q).frame (tbl.mono (Direct.UserState.pages_area q)),
    ready.tables.installed⟩

theorem ExecLoadVisit.pages (v : ExecLoadVisit w e sig b k i j a n t d)
    (post : InodeLoadPost i 0x123fea8 (view d) z) (mt : Matches z (view f)) :
    StackPages i 0 f.cpu.external := by
  obtain ⟨_,_,_,unmap,_⟩ := v.route
  exact (StackPages.loaded v.caller (execElfFrame post) unmap.installed).frame
    (mt.mem.mono fun q hp => Direct.Inputs.tables (Direct.UserState.pages_area i q hp))

structure ExecLoaded (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (i : Fin 16) (j : Nat) (a : PlatformState)
    (n l : Nat) (f : PlatformState) : Prop extends ExecKernelVisit w e sig b i j a l f where
  result : ExecInodeReturn w e sig b k i j a n l f
  header : Frame ExecHeader a.cpu.external f.cpu.external
  saved : ∃ rs m, ExecSaved rs m f.cpu.external
  src : ExecLoadData f.cpu.external n
  stack : StackInput i 0 f.cpu.external

theorem ExecInodeReturn.loaded (r : ExecInodeReturn w e sig b k i j a n l f)
    (hb : Booted pin w e b) : ExecLoaded w e sig b k i j a n l f := by
  obtain ⟨t,d,v,path,_,ready,kern,kept,data,z,post,mt,_⟩ := r.route
  have sec := path.map (Q := HighCert.KernelSecure (fun _ => False)
    (UserCopy.Bulk.slotStores true i) w e sig) fun _ _ _ _ _ s => ExecElfTick.secure s
  have img := execElfImage post mt.direct ready.toReady v.selected.image
  have sel := HighCert.KernelSecure.selected sec v.selected ready.toReady kern kept data img
  have frame := execElfFrame post
  have head : Frame ExecHeader d.cpu.external f.cpu.external :=
    (frame.mono fun _ h => ExecHeader.load h i).trans
      (mt.direct.mem.mono fun _ h => ExecHeader.input h)
  have files : Frame TableBytes d.cpu.external f.cpu.external :=
    (frame.mono fun _ h => execElfTable h i).trans
      (mt.direct.mem.mono fun _ h => h.records.input)
  have payload : Frame ExecCommitBytes d.cpu.external f.cpu.external :=
    (frame.mono fun _ h => execElfCommitBytes h i).trans
      (mt.direct.mem.mono fun _ h => ExecCommitBytes.input h)
  have visits := path.map (Q := ExecAdvance w e sig b) fun _ _ _ _ _ s =>
    ExecElfTick.advance s hb.1
  have visit := v.toExecKernelVisit.advance hb visits sel data head files
  obtain ⟨rs,m,saved⟩ := v.saved
  exact ⟨visit,r,v.header.trans head,⟨rs,m,saved.keep payload⟩,
    v.src.frame payload (sizes_of_table files),
    visit.resources.io.data,sel.image.slots i,visit.resources.io.slots i,v.pages post mt.direct⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
