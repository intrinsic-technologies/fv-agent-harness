import Kernel.Proofs.ProcessFilePoolOpenTrack
import Kernel.Proofs.ProcessOutOpenDescriptor

namespace Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open ProcessView.Files (Inode generation)
open SlotModel
open SlotModel.FsRecovery.Close (ReleaseAll)
open SlotModel.FsRun.SysOpen (segOfLeaves Area)
open SlotModel.FsRun.Pipe2.Pool (Used)
open Registry.PC.Avoid (OtherCert)
open NetRun.DenialVisit (Leaf Widen LeafCert)
open RunGuardCold.Fresh (SegEnd)
open ProcessFilePool (Headers)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k n : Nat} {b a c : PlatformState} {x : View} {Q : View → Prop}
  {P : Addr → Prop} {u : Inode} {S : Resume.Post}

def Field (u : Inode) (p : Addr) : Prop := Window (inodeAddr u.val).toNat 8 p

theorem sameField (fr : Frame (Field u) a.cpu.external c.cpu.external) :
    generation c.cpu.external u = generation a.cpu.external u := by
  rw [ProcessFiles.generation_read,ProcessFiles.generation_read]
  have := inodeAddr_bounds u.isLt
  exact fr.load (a := inodeAddr u.val) (n := 64)
    ⟨by omega,by omega,fun _ lo hi => ⟨lo,hi⟩⟩

theorem field (q : Addr) (h : Field u q) : Widen Journal q := by
  unfold Field Window at h
  exact .inl (.inr ⟨u.val,q.toNat - (inodeAddr u.val).toNat,u.isLt,by omega,by omega,
    .inl (by omega)⟩)

theorem used (q : Addr) (h : Used a.cpu.external q) : Widen Journal q :=
  .inl (.inl (.inr h.headers.files))

theorem area (q : Addr) (h : Widen Journal q) : ¬ Area q := by
  unfold Area Window
  rcases h with ((role | files) | guard) | pass
  · have := Registry.role_below role
    omega
  · have := Registry.file_bounds files
    omega
  · have := guard.bounds
    omega
  · have := pass.bounds
    omega

theorem widen (q : Addr) (h : Widen Journal q) : Widen Journal q := h

theorem input (q : Addr) (h : Widen Journal q) : Inputs q := by
  rcases h with (old | mem) | other
  · exact Registry.PC.Journal.kept_input old
  · exact mem.input
  · exact other.input

theorem subset (q : Addr) (h : Widen ReleaseAll q) : Widen Journal q :=
  OpenVisit.widen q (OpenVisit.subset q h)

variable [Kernel.Proofs.NetworkConfig]

theorem follow (handler : KernelHandler w e sig) (rd : SlotModel.Ready w e a)
    (kc : SlotModel.KernelState a) (mt : Matches x (view a))
    (cert : OtherCert P n x Q) (inp : ∀ q, P q → Inputs q)
    (sub : ∀ q, Widen ReleaseAll q → P q)
    (keepFile : ∀ q, Used a.cpu.external q → P q)
    (protect : ∀ u, ProcessFilePool.Present a u → ∀ q, Field u q → P q) :
    Tracked e sig Step n k a (fun l c =>
      SegEnd w e sig b k a l c ∧ (restricted w a.cpu.external → restricted w c.cpu.external) ∧
      ∃ y, Q y ∧ Matches y (view c)) := by
  have path := Registry.PC.Avoid.followOther (i := k) inp handler rd kc cert mt
  refine (path.history.map (Q := Step) (fun _ _ _ _ _ hit => hit.1.1.kernel.priv.1)).weaken ?_
  rintro l c ⟨route,_,post,seg,keep,data,_,y,ok,rel⟩
  have leaves : Span e sig (Leaf ReleaseAll w e sig) k a l c := by
    apply route.map
    rintro _ _ _ _ _ ⟨⟨log,skip⟩,other⟩
    exact ⟨⟨log.mono sub,skip⟩,other⟩
  refine ⟨⟨segOfLeaves rd.world leaves rd post seg keep data,?_,y,ok,rel⟩,?_⟩
  · intro hm
    exact leaves.fold (fun _ d => restricted w d.cpu.external) hm
      fun _ _ _ _ old _ hit => old.frame (hit.1.1.kernel.run.frame.mono fun _ hp => .inr (.inr hp))
  · refine ⟨Held.used route fun hit => hit.1.1.frame.mono keepFile,?_⟩
    intro v pos
    apply route.map
    intro _ _ _ _ _ hit
    exact sameField (hit.1.1.frame.mono (protect v pos))

theorem relStepRP (handler : SlotModel.KernelHandler w e sig) (rd : SlotModel.Ready w e a)
    (kc : SlotModel.KernelState a) (hm : restricted w a.cpu.external) (mt : Matches x (view a))
    (cert : LeafCert Journal n x Q)
    (next : ∀ l c y, SegEnd w e sig b k a l c → restricted w c.cpu.external → Q y →
      Matches y (view c) → ∃ m, Tracked e sig Step m l c S) :
    ∃ m, Tracked e sig Step m k a S := by
  have path := Pool.follow (k := k) (b := b) handler rd kc mt cert input subset
    used (fun _ _ => field)
  obtain ⟨m,total⟩ := Tracked.bindVariable path (S := S) (by
    rintro l c ⟨seg,hc,y,q,rel⟩
    exact next l c y seg (hc hm) q rel)
  exact ⟨n+m,total⟩

theorem relStepP (handler : SlotModel.KernelHandler w e sig) (rd : SlotModel.Ready w e a)
    (kc : SlotModel.KernelState a) (mt : Matches x (view a))
    (cert : LeafCert Journal n x Q)
    (next : ∀ l c y, SegEnd w e sig b k a l c → Q y → Matches y (view c) →
      ∃ m, Tracked e sig Step m l c S) :
    ∃ m, Tracked e sig Step m k a S := by
  have path := Pool.follow (k := k) (b := b) handler rd kc mt cert input subset
    used (fun _ _ => field)
  obtain ⟨m,total⟩ := Tracked.bindVariable path (S := S) (by
    rintro l c ⟨seg,_,y,q,rel⟩
    exact next l c y seg q rel)
  exact ⟨n+m,total⟩

end Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool
