import Kernel.Proofs.ProcessFilesDupSites
import Kernel.Proofs.ProcessFilesRouted
import Kernel.Proofs.ProcessFilesReply

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Reap
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.FsRun (RuntimeTables Records poolWords)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Fresh Origin AnswerWords
  AtDispatchEntry AtSchedule raxCell stateCell)
open Kernel.Proofs.Direct.Schedule (procTF procTF_nat)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseP fixed_high fixed_low)
open Kernel.Proofs.Direct.NetRun.DenialVisit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {i : Fin 16} {ip : Addr} {j k : Nat} {s : TraceStates}
  {u x y z t : View}

theorem splitDup (o : Origin s j i ip u) (fresh : Fresh i u y)
    (hd : SysTransition.Handler y 28 0x200cae x) (mt : Matches x (view c))
    (rt : RuntimeTables w (view c).ram) :
    ProcessFiles.Ordinary.LeafCert (ReleaseP (UseSet (view c) i rt.files))
      (prologueCost (view c) i + tailCost (view c) i rt.files) (view c)
      (fun z => Dup2Post (view c) i 0x200cae poolWords rt.files z ∧
        Dup2Exit w i (view c) rt.files z ∧ LeafCert (ReleaseP (UseSet (view c) i rt.files)) 14 z
        (fun t => AtSchedule t ∧
        t.ram = memStore z.ram (raxCell i) z.regs[0])) := by
  have pc : (view c).pc = 0x202df0 := mt.pc.trans hd.pc
  have sp : (view c).regs[4] = 0x123ff18 := by
    rw [mt.regs,hd.keep 4 (by decide) (by decide),fresh.spAt]
  have entry : Fcntl.Caller (view c) i 0x200cae :=
    (Desc.dup2Caller fresh.toCaller (by rw [fresh.spAt]; unfold Fcntl.Stack; decide) hd).actual mt
  apply (Kernel.Proofs.FileDupReplay.Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Reap.sys_dup2V (words := poolWords) pc entry (by rw [sp]; decide)
    rt.files rt.balanced rt.boot.fs (by unfold poolWords; decide)).weaken
  intro z post
  have ex := dup2Exit entry sp rt rt.files post
  have rep : SysTransition.Reply i z := by
    refine ⟨ex.pc,?_,?_,?_⟩
    · rw [ex.sp,sp]; rfl
    · rw [ex.bx,mt.regs]
      exact (hd.keep 3 (by decide) (by decide)).trans fresh.bx
    · rw [ex.r15,mt.regs]
      exact (hd.keep 15 (by decide) (by decide)).trans fresh.stride
  have top : memLoad z.ram 0x123ff48 64 = 0x2070b2 := by
    have one : memLoad z.ram 0x123ff48 64 = memLoad (view c).ram 0x123ff48 64 :=
      ex.frame.load ⟨by decide,by decide,fun _ lo _ => fixed_high room96 (Nat.le_trans (by decide) lo)⟩
    have two : memLoad (view c).ram 0x123ff48 64 = memLoad x.ram 0x123ff48 64 :=
      mt.mem.load (by direct_bounds)
    rw [one,two,hd.mem,SysTransition.pushed,fresh.spAt]
    exact (read_past _ _ _ _ _ (by decide)).trans fresh.ret.read
  have ready : memLoad z.ram (stateCell i) 32 = 1 := by
    have st := SysTransition.state_nat i
    have hy := FsRecovery.SysClose.fresh_ready o fresh
    have hx : memLoad x.ram (stateCell i) 32 = 1 :=
      ((dup2_handler_frame fresh hd).load
        ⟨by omega,by omega,fun _ _ _ => by unfold Records; omega⟩).trans hy
    have hc : memLoad (view c).ram (stateCell i) 32 = 1 :=
      (mt.mem.load ⟨by omega,by omega,fun _ _ _ => Records.input (by unfold Records; omega)⟩).trans hx
    exact (ex.frame.load ⟨by omega,by omega,fun _ _ _ => fixed_low room96
      (by unfold FsRecovery.Close.OutsideTable; omega) (by omega)⟩).trans hc
  exact ⟨post,ex,FsRecovery.SysClose.framedRelease
    (SlotModel.ProcessKill.Framed.Safe.Reply.nonblocking rep top ready ex.value)⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Reap

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Transport
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.FsRun (RuntimeTables poolWords)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Origin Fresh number popped_keep
  AtSchedule raxCell stateCell)
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseP UsedAt runtime_valid)
open SlotModel.FsRun.Dup2
open SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits LeafCert Leaf Widen)
open ProcessView.Files (Applied)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {x y u : View} {i : Fin 16} {U : Fin 4 → Prop} {w : InitialWorld}

variable {e : PlatformEnv} {sig : SignalSchedule} {b c : PlatformState}
  {j n t l : Nat} {ip : Addr}

def DupAt (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip : Addr) : Resume.Post := fun t c =>
  ∃ k a, Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a ∧
    AtDispatchEntry w e sig b j i ip k a ∧
    ∃ m h x y, ∃ rt : RuntimeTables w (view h).ram, Span e sig (SlotModel.SysTransition.History.Step w e sig) k a m h ∧
    Span e sig (Registry.PC.Avoid.Step (ReleaseP (UseSet (view h) i rt.files)) w e sig) m h t c ∧
    Fresh i (view a) y ∧ SlotModel.SysTransition.Handler y 28 0x200cae x ∧ Matches x (view h) ∧
    SlotModel.Selected w e i h ∧ SlotModel.Kept a h ∧ SlotModel.DataKept a h ∧
    SlotModel.Ready w e c ∧ SlotModel.KernelState c ∧ SlotModel.Kept h c ∧ SlotModel.DataKept h c ∧
    ∃ v, Dup2Post (view h) i 0x200cae poolWords rt.files v ∧ Dup2Exit w i (view h) rt.files v ∧
      LeafCert (ReleaseP (UseSet (view h) i rt.files)) 14 v
        (fun z => AtSchedule z ∧ z.ram = memStore v.ram (raxCell i) v.regs[0]) ∧ Matches v (view c)

theorem DupAt.status (ans : DupAt w e sig b j i ip t c) :
    c.cpu.CPL = 0 ∧ c.cpu.RIP = 0x200cae := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rd,_,_,_,_,_,ex,_,mt⟩ := ans
  exact ⟨rd.core.priv,mt.pc.trans ex.pc⟩

theorem dupPlan (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 28) :
    Resume.PrefixPlan e sig (Prior (fun k x y o =>
      SlotModel.SysTransition.Driver.Framed.Prefix w e sig k x y o ∨
        ∃ P, Leaf P w e sig k x y o)) (j+1) (traceWith e sig b (j+1))
      (DupAt w e sig b j i ip) := by
  apply ((route call nr (by decide)).map (Q := Prior (fun k x y o =>
      SlotModel.SysTransition.Driver.Framed.Prefix w e sig k x y o ∨
        ∃ P, Leaf P w e sig k x y o))
    (fun _ _ _ _ _ s => ⟨.inl s.1,s.2⟩)).bind
  rintro m h ⟨k,a,pre,src,hist,sel,kp,dk,x,y,fresh,hd,mt⟩
  have rt : RuntimeTables w a.cpu.external :=
    ent.src.resources.tables.frame (src.frame.mono fun _ hp => Direct.FsRun.Records.input hp)
  have rtc : RuntimeTables w (view h).ram := tablesAtDup2 fresh hd mt rt sel.ready
  have cert := SlotModel.FsRun.Dup2.Reap.splitDup src.origin fresh hd mt rtc
  have plan := Ordinary.followOther (i := m) (sig := sig)
    (Widen.input fun _ hp => ReleaseP.input hp) (SlotModel.kernelHandler call.env)
    sel.ready sel.kernel cert (.refl _)
  apply (plan.history.toPrefix.map (Q := Prior (fun k x y o =>
      SlotModel.SysTransition.Driver.Framed.Prefix w e sig k x y o ∨
        ∃ P, Leaf P w e sig k x y o))
    (fun _ _ _ _ _ s => ⟨.inr ⟨ReleaseP (UseSet (view h) i rtc.files),s.original⟩,
      s.1.1.kernel.priv.1,s.2.2⟩)).weaken
  rintro t c ⟨wide,_,rd,kc,kp2,dk2,_,v,⟨post,ex,reply⟩,vm⟩
  exact ⟨k,a,pre,src,m,h,x,y,rtc,hist,wide.map (fun _ _ _ _ _ s => Leaf.original s.original),
    fresh,hd,mt,sel,kp,dk,rd,kc,kp2,dk2,v,post,ex,reply,vm⟩

theorem dupResult (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 28)
    (lt : j < l) (seen : (traceWith e sig b l).cpu.CPL = 3 ∨
      (traceWith e sig b l).cpu.RIP = 0x200cae) :
    ∃ t ≤ l, Applied (traceWith e sig b) j t ∧
      DupAt w e sig b j i ip t (traceWith e sig b t) :=
  atResult call.covered (dupPlan ent call nr) (fun _ _ h => h.status) lt seen

end Kernel.Proofs.Direct.ProcessFiles
