import Kernel.Proofs.ProcessSetupExitReply
import Kernel.Proofs.VisitRandomCallLocalPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.RandomRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall CodeCheck)
open Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed (Prefix)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (FreshKeep Pick)
open RunGuardCold (StrongParkTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i : Fin 16} {ip : Addr} {j n : Nat}

theorem randomTables (entry : PhysicalEntry VisitInvariant w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr : regRax (traceWith e sig b j).cpu = 33) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (CallTick i w e sig b) m (j+1) (traceWith e sig b (j+1))
      (ProcessSetup.Exit.Nonblocking w e sig b j i ip) := by
  have hw : valid w := entry.here.boot.1
  have he := call.env
  obtain ⟨c0,plan1⟩ := entryPlan call nr
  have mem0 : restricted w (traceWith e sig b (j+1)).cpu.external :=
    (boot_restricted entry.here.boot).frame (entry.here.intact.frame.mono fun _ hp => .inr (.inr hp))
  obtain ⟨m,plan⟩ := RunGuardCold.Cost.bindVariable (plan1.history.map (Q := CallTick i w e sig b)
      fun _ _ _ _ _ s => .inl s)
    (S := ProcessSetup.Exit.Nonblocking w e sig b j i ip) (by
    rintro l c ⟨_,_,k,a,pre,lo0,ent,hist,lo,sel,kp,dk,x,⟨y,fresh,hd⟩,mt⟩
    have hd33 : SysTransition.Handler y 33 0x200cae x := by
      rw [nr] at hd
      exact hd
    have inp := entryInputs call entry.src pre hist sel fresh hd33 mt
    have hm : restricted w c.cpu.external :=
      UserAlloc.Vm.restrictedSpan (model := b)
        ((pre.map fun _ _ _ _ _ s => ⟨s.tick b,KeyHandoff.GuardCheck.pid s⟩).trans
          (hist.map fun _ _ _ _ _ s => (RunGuardCold.Altered.Step.ofHistory s).checked)) mem0
    obtain ⟨nb,planb⟩ := bodyPaired (sig := sig) (l := l) hw he b inp sel.root hm
    have carried := SysTransition.costCarry
      (X := fun _ z _ _ => UserRun.TrapBacked z.cpu.external)
      (H := fun _ z => UserRun.TrapBacked z.cpu.external) planb.history sel.memory.trap
      (fun _ hit cur => ⟨cur,SysTransition.TrapSecure.trapBacked
        (SysTransition.CodeCheck.control hit.1.1).1 cur⟩)
    refine ⟨nb,(carried.history.map (Q := CallTick i w e sig b) fun _ _ _ _ _ h => .inr h).weaken ?_⟩
    rintro l2 c2 ⟨_,le,⟨⟨spanP,_,⟨⟨spanR,_,⟨⟨res,kc2⟩,_⟩⟩,_⟩⟩,_⟩⟩
    have body : Span e sig (RunGuardCold.Fresh.Tick w e sig b) l c l2 c2 :=
      spanP.map fun _ _ _ _ _ h => .inr (.inr h.2)
    have secure : Span e sig (SlotModel.HighCert.TrapSecure (fun _ => False)
        (RandomRun.UserWrite i) w e sig) l c l2 c2 :=
      spanP.map fun _ _ _ _ _ h => (SysTransition.CodeCheck.control h.1.1).1
    have mxB : FxState.ValidMXCSR c.cpu.MXCSR → FxState.ValidMXCSR c2.cpu.MXCSR :=
      RunGuardCold.mxcsrSpan spanR fun h => (SysTransition.CodeCheck.check (h.1.widen h.2)).1.2
    have rp := randomFinish entry.src call pre ent hist sel.ready sel.kernel kp dk fresh hd33 mt
      body secure mxB res kc2
    have value : (view c2).regs[0] ≠ KernelObjects.Dispatch.kBlock := by
      obtain ⟨_,_,_,_,_,_,z,out,rel,_⟩ := res
      have hv : (view c2).regs[0] = z.regs[0] := by rw [rel.regs]
      intro eq
      apply out.active
      rw [← hv,eq]
    have fJA : Frame Direct.FsRun.TableBytes (traceWith e sig b j).cpu.external a.cpu.external :=
      ent.frame.mono fun _ hp => hp.records.input
    have fAC : Frame Direct.FsRun.TableBytes a.cpu.external c.cpu.external :=
      (RunGuardCold.Fresh.toEntry fresh hd33 mt).mono fun _ hp => ⟨hp.records.input,hp.call i⟩
    have fCC : Frame Direct.FsRun.TableBytes c.cpu.external c2.cpu.external := by
      obtain ⟨_,_,_,_,_,_,z,out,rel,_⟩ := res
      exact (out.frame.mono fun _ hp => below_protected _ hp.records.2).trans
        (rel.mem.mono fun _ hp => Direct.HighCert.Support.inputs _ hp.records.input)
    exact ⟨rp,value,(fJA.trans fAC).trans fCC⟩)
  exact ⟨c0+183+m,by omega,plan⟩

end Kernel.Proofs.Direct.SlotModel.RandomRow
