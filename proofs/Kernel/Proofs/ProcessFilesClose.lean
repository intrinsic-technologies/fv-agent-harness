import Kernel.Proofs.ProcessFilesRouted
import Kernel.Proofs.ProcessFilesCloseSites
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
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseP UsedAt runtime_valid)
open SlotModel.FsRecovery.SysClose
open SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits LeafCert Leaf Widen)
open ProcessView.Files (Applied)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {x y u : View} {i : Fin 16} {U : Fin 4 → Prop} {w : InitialWorld}

omit [Kernel.Proofs.NetworkConfig] in
theorem closeCert (fresh : Fresh i u y) (handler : SlotModel.SysTransition.Handler y 5 0x200cae x)
    (rt : RuntimeTables w y.ram) (ready : memLoad y.ram (stateCell i) 32 = 1)
    (keep : ∀ q, U q → UsedAt (closedRam x i) q) :
    Ordinary.LeafCert (ReleaseP U) (cost x i 0x123ff18) x
      (fun v => Exit x i 0x123ff18 0x200cae poolWords v ∧
        LeafCert (ReleaseP U) 14 v (fun z => AtSchedule z ∧ RuntimeTables w z.ram ∧
          z.ram = memStore v.ram (raxCell i) (result x i))) := by
  have sp := (handler.keep 4 (by decide) (by decide)).trans fresh.spAt
  have arg := (handler.keep 7 (by decide) (by decide)).trans fresh.proc
  have bx := (handler.keep 3 (by decide) (by decide)).trans fresh.bx
  have stride := (handler.keep 15 (by decide) (by decide)).trans fresh.stride
  have ret := handler.word
  rw [sp] at ret
  have ram : x.ram = memStore y.ram 0x123ff10 y.regs[5] := by
    rw [handler.mem,SlotModel.SysTransition.pushed,fresh.spAt]; rfl
  have fr : Frame Direct.FsRun.Records y.ram x.ram := by
    rw [ram]
    intro p hp
    apply (Linked.store_frame y.ram 0x123ff10 y.regs[5] (by decide)).outside
    simp only [outside_cons,outside_nil,BitVec.reduceToNat]
    unfold Direct.FsRun.Records at hp
    omega
  have cur : memLoad x.ram (stateCell i) 32 = 1 := by
    have := SlotModel.SysTransition.state_nat i
    exact (fr.load ⟨by omega,by omega,fun _ _ _ => by unfold Direct.FsRun.Records; omega⟩).trans ready
  have marker : memLoad x.ram 0x123ff48 64 = 0x2070b2 := by
    rw [ram]
    exact (read_past _ _ _ _ _ (by decide)).trans fresh.ret.read
  have tables := rt.frame fr
  have pc : x.pc = 0x202ac0 := handler.pc
  apply (Kernel.Proofs.FileCloseReplay.Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.Reap.sysCloseAvoid (U := U) (runtime_valid tables)
    (Nat.le_of_lt Direct.FsRun.pool_size.2.2) room fresh.low pc sp arg ret keep).weaken
  intro v h
  refine ⟨h,?_⟩
  apply (framedRelease (SlotModel.ProcessKill.Framed.Safe.Reply.nonblocking (h.reply bx stride)
    (h.marker marker) (h.ready cur) h.nonblocking)).weaken
  rintro z ⟨atSched,mem⟩
  refine ⟨atSched,?_,by rw [mem,h.ax]⟩
  rw [mem]
  exact returned_tables (h.runtime room tables) i _

variable {e : PlatformEnv} {sig : SignalSchedule} {b c : PlatformState}
  {j n t l : Nat} {ip : Addr}

def CloseAt (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip : Addr) : Resume.Post := fun t c =>
  ∃ k a, Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a ∧
    AtDispatchEntry w e sig b j i ip k a ∧
    ∃ m h x y, Span e sig (SlotModel.SysTransition.History.Step w e sig) k a m h ∧
    Span e sig (Registry.PC.Avoid.Step (ReleaseP (UsedAt (closedRam x i))) w e sig) m h t c ∧
    Fresh i (view a) y ∧ SlotModel.SysTransition.Handler y 5 0x200cae x ∧ Matches x (view h) ∧
    SlotModel.Selected w e i h ∧ SlotModel.Kept a h ∧ SlotModel.DataKept a h ∧
    SlotModel.Ready w e c ∧ SlotModel.KernelState c ∧ SlotModel.Kept h c ∧ SlotModel.DataKept h c ∧
    ∃ v, Exit x i 0x123ff18 0x200cae poolWords v ∧
      LeafCert (ReleaseP (UsedAt (closedRam x i))) 14 v
        (fun z => AtSchedule z ∧ RuntimeTables w z.ram ∧
          z.ram = memStore v.ram (raxCell i) (result x i)) ∧ Matches v (view c)

theorem CloseAt.status (ans : CloseAt w e sig b j i ip t c) :
    c.cpu.CPL = 0 ∧ c.cpu.RIP = 0x200cae := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rd,_,_,_,_,ex,_,mt⟩ := ans
  exact ⟨rd.core.priv,mt.pc.trans ex.pc⟩

theorem closePlan (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 5) :
    Resume.PrefixPlan e sig (Prior (fun k x y o =>
      SlotModel.SysTransition.Driver.Framed.Prefix w e sig k x y o ∨
        ∃ P, Leaf P w e sig k x y o)) (j+1) (traceWith e sig b (j+1))
      (CloseAt w e sig b j i ip) := by
  apply ((route call nr (by decide)).map (Q := Prior (fun k x y o =>
      SlotModel.SysTransition.Driver.Framed.Prefix w e sig k x y o ∨
        ∃ P, Leaf P w e sig k x y o))
    (fun _ _ _ _ _ s => ⟨.inl s.1,s.2⟩)).bind
  rintro m h ⟨k,a,pre,src,hist,sel,kp,dk,x,y,fresh,hd,mt⟩
  have rt : RuntimeTables w a.cpu.external :=
    ent.src.resources.tables.frame (src.frame.mono fun _ hp => Direct.FsRun.Records.input hp)
  have cert := closeCert (U := UsedAt (closedRam x i)) fresh hd
    (handler_tables fresh hd rt sel.ready mt) (fresh_ready src.origin fresh) fun _ h => h
  have plan := Ordinary.followOther (i := m) (sig := sig)
    (Widen.input fun _ hp => ReleaseP.input hp) (SlotModel.kernelHandler call.env)
    sel.ready sel.kernel cert mt
  apply (plan.history.toPrefix.map (Q := Prior (fun k x y o =>
      SlotModel.SysTransition.Driver.Framed.Prefix w e sig k x y o ∨
        ∃ P, Leaf P w e sig k x y o))
    (fun _ _ _ _ _ s => ⟨.inr ⟨ReleaseP (UsedAt (closedRam x i)),s.original⟩,
      s.1.1.kernel.priv.1,s.2.2⟩)).weaken
  rintro t c ⟨wide,_,rd,kc,kp2,dk2,_,v,⟨ex,reply⟩,vm⟩
  exact ⟨k,a,pre,src,m,h,x,y,hist,wide.map (fun _ _ _ _ _ s => Leaf.original s.original),
    fresh,hd,mt,sel,kp,dk,rd,kc,kp2,dk2,v,ex,reply,vm⟩

theorem closeResult (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 5)
    (lt : j < l) (seen : (traceWith e sig b l).cpu.CPL = 3 ∨
      (traceWith e sig b l).cpu.RIP = 0x200cae) :
    ∃ t ≤ l, Applied (traceWith e sig b) j t ∧
      CloseAt w e sig b j i ip t (traceWith e sig b t) :=
  atResult call.covered (closePlan ent call nr) (fun _ _ h => h.status) lt seen

end Kernel.Proofs.Direct.ProcessFiles
