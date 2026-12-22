import Kernel.Proofs.ProcessFilesRouted
import Kernel.Proofs.ProcessFilesSeekSites
import Kernel.Proofs.ProcessFilesReply

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Transport
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.FsRun (RuntimeTables poolWords)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Origin Fresh number popped_keep
  AtSchedule raxCell stateCell)
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseP ReleaseAll)
open SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits LeafCert Leaf Widen)
open ProcessView.Files (Applied)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

open SlotModel.SysSeek (Entry Returned choose enter seek_tables)
variable {w : InitialWorld} {i : Fin 16} {e : PlatformEnv} {sig : SignalSchedule} {b c : PlatformState}
  {j n t l : Nat} {ip : Addr}

def SeekAt (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip : Addr) : Resume.Post := fun t c =>
  ∃ k a, Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a ∧
    AtDispatchEntry w e sig b j i ip k a ∧
    ∃ m h x, Span e sig (SlotModel.SysTransition.History.Step w e sig) k a m h ∧
    Span e sig (Registry.PC.Avoid.Step ReleaseAll w e sig) m h t c ∧
    SlotModel.SysSeek.Entry i (view a) x ∧ Matches x (view h) ∧ RuntimeTables w x.ram ∧
    SlotModel.Selected w e i h ∧ SlotModel.Kept a h ∧ SlotModel.DataKept a h ∧
    SlotModel.Ready w e c ∧ SlotModel.KernelState c ∧ SlotModel.Kept h c ∧ SlotModel.DataKept h c ∧
    ∃ v, Returned x (choose x.ram i x.regs[6] x.regs[2] x.regs[1]) v ∧ Matches v (view c)

theorem SeekAt.status (ans : SeekAt w e sig b j i ip t c) :
    c.cpu.CPL = 0 ∧ c.cpu.RIP = 0x200cae := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rd,_,_,_,_,ex,mt⟩ := ans
  exact ⟨rd.core.priv,mt.pc.trans ex.pc⟩

theorem seekPlan (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 6) :
    Resume.PrefixPlan e sig (Prior (fun k x y o =>
      SlotModel.SysTransition.Driver.Framed.Prefix w e sig k x y o ∨
        ∃ P, Leaf P w e sig k x y o)) (j+1) (traceWith e sig b (j+1))
      (SeekAt w e sig b j i ip) := by
  apply ((route call nr (by decide)).map (Q := Prior (fun k x y o =>
      SlotModel.SysTransition.Driver.Framed.Prefix w e sig k x y o ∨
        ∃ P, Leaf P w e sig k x y o))
    (fun _ _ _ _ _ s => ⟨.inl s.1,s.2⟩)).bind
  rintro m h ⟨k,a,pre,src,hist,sel,kp,dk,x,y,fresh,hd,mt⟩
  have rt : RuntimeTables w a.cpu.external :=
    ent.src.resources.tables.frame (src.frame.mono fun _ hp => Direct.FsRun.Records.input hp)
  have rx := seek_tables fresh hd rt sel.ready mt
  have raw : regRax (traceWith e sig b j).cpu = 6 := BitVec.eq_of_toNat_eq nr
  have start : SlotModel.SysSeek.Entry i (view a) x := enter src.origin raw fresh hd
  have cert := Kernel.Proofs.FileSeekReplay.Kernel.Proofs.Direct.SlotModel.SysSeek.Replay.run
    start.pc start.sp start.proc start.ret rx.files rx.balanced
  have plan := Ordinary.followOther (i := m) (sig := sig)
    (Widen.input fun _ hp => ReleaseP.input hp) (SlotModel.kernelHandler call.env)
    sel.ready sel.kernel cert mt
  apply (plan.history.toPrefix.map (Q := Prior (fun k x y o =>
      SlotModel.SysTransition.Driver.Framed.Prefix w e sig k x y o ∨
        ∃ P, Leaf P w e sig k x y o))
    (fun _ _ _ _ _ s => ⟨.inr ⟨ReleaseAll,s.original⟩,
      s.1.1.kernel.priv.1,s.2.2⟩)).weaken
  rintro t c ⟨wide,_,rd,kc,kp2,dk2,_,v,ex,vm⟩
  exact ⟨k,a,pre,src,m,h,x,hist,wide.map (fun _ _ _ _ _ s => Leaf.original s.original),
    start,mt,rx,sel,kp,dk,rd,kc,kp2,dk2,v,ex,vm⟩

theorem seekResult (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 6)
    (lt : j < l) (seen : (traceWith e sig b l).cpu.CPL = 3 ∨
      (traceWith e sig b l).cpu.RIP = 0x200cae) :
    ∃ t ≤ l, Applied (traceWith e sig b) j t ∧
      SeekAt w e sig b j i ip t (traceWith e sig b t) :=
  atResult call.covered (seekPlan ent call nr) (fun _ _ h => h.status) lt seen

end Kernel.Proofs.Direct.ProcessFiles
