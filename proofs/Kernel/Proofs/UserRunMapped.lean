import Kernel.Proofs.UserRunPid
import Kernel.Proofs.UserInstrCallMapped
import Kernel.Proofs.UserRunCode
import Kernel.Proofs.UserRunOwner
import Kernel.Proofs.UserRunSlice

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Proofs.Checked.Execution
open Kernel.Spec.PageTable
open SlotModel.FaultDispatch (Owner)
open SlotModel.SysTransition (IssuedCall)
open ProcessRun (Roles)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {b c : PlatformState} {i : Fin 16}

theorem AtUser.mappedSyscall (src : AtUser w sig k i c)
    (p : Resume.Boundary (RunPrefix I) w e sig b k c)
    (pass : CanFetch e (raiseSignal (sig k) c))
    (owner : Owner i c) (roles : Roles (traceWith e sig b) k)
    (dev : RunService.UserBoundary w e sig b k c)
    (b0 : userMappedByte c.cpu.external c.cpu.RIP.toNat 0x0f i)
    (b1 : userMappedByte c.cpu.external (c.cpu.RIP + 1).toNat 5 i) :
    let d := traceWith e sig b (k+1)
    let obs := obsWith e sig b k
    Transition w e sig b k c i d obs ∧ UserEdge w e sig b i k c d obs ∧
      IssuedCall w e sig b k i 3 (BitVec.add (BitVec.add c.cpu.RIP 1#64) 1#64) := by
  let a := raiseSignal (sig k) c
  letI : Bindings := bindAt e a
  have fields := (raised_fields (sig k) c).2.2.2.2
  have first : userMappedByte a.cpu.external a.cpu.RIP.toNat 0x0f i := by
    rw [fields.1,fields.2.1]
    exact b0
  have second : userMappedByte a.cpu.external (a.cpu.RIP + 1).toNat 5 i := by
    rw [fields.1,fields.2.1]
    exact b1
  have dec := (src.inputs (e := e) p.boot.2.1).1
  have op := dec.mappedCall first second
  obtain ⟨chk,_,tr,call⟩ := src.syscall p pass op rfl
  have atK := at_prefix p
  have issue := tr.dispatchCall atK call roles owner
  change IssuedCall w e sig b k i 3 (BitVec.add (BitVec.add a.cpu.RIP 1#64) 1#64) at issue
  rw [fields.2.1] at issue
  obtain ⟨_,next,obs⟩ := tr.edge.actual atK.state atK.covered
  rw [next,obs]
  exact ⟨tr,tr.userEdge p chk dev,issue⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem AtUser.pidDecode (src : AtUser w sig k i c) (he : EnvValid c6iMetalLayout e)
    (b0 : userMappedByte c.cpu.external c.cpu.RIP.toNat 0xb8 i)
    (b1 : userMappedByte c.cpu.external (c.cpu.RIP + 1).toNat 31 i)
    (b2 : userMappedByte c.cpu.external (c.cpu.RIP + 2).toNat 0 i)
    (b3 : userMappedByte c.cpu.external (c.cpu.RIP + 3).toNat 0 i)
    (b4 : userMappedByte c.cpu.external (c.cpu.RIP + 4).toNat 0 i) :
    let a := raiseSignal (sig k) c
    letI : Bindings := bindAt e a
    let s := fetchInput (input e a)
    UserInstr.PathReplay i s ∧ Fetch_And_Execute.run s = some (.ok (),pidMove s) := by
  let a := raiseSignal (sig k) c
  letI : Bindings := bindAt e a
  let s := fetchInput (input e a)
  have fields := (raised_fields (sig k) c).2.2.2.2
  have bytes : userMappedByte a.cpu.external a.cpu.RIP.toNat 0xb8 i ∧
      userMappedByte a.cpu.external (a.cpu.RIP + 1).toNat 31 i ∧
      userMappedByte a.cpu.external (a.cpu.RIP + 2).toNat 0 i ∧
      userMappedByte a.cpu.external (a.cpu.RIP + 3).toNat 0 i ∧
      userMappedByte a.cpu.external (a.cpu.RIP + 4).toNat 0 i := by
    rw [fields.1,fields.2.1]
    exact ⟨b0,b1,b2,b3,b4⟩
  obtain ⟨x0,x1,x2,x3,x4⟩ := bytes
  have dec := (src.inputs he).1
  obtain ⟨op,execute⟩ := dec.mappedGetpid x0 x1 x2 x3 x4
  have v := UserInstr.Prefix.Variant.self i s
  exact ⟨op.movWideImm dec (by decide),op.ok v (execute s v)⟩

theorem AtUser.mappedPid (src : AtUser w sig k i c)
    (p : Resume.Boundary (RunPrefix I) w e sig b k c)
    (pass : CanFetch e (raiseSignal (sig k) c))
    (dev : RunService.UserBoundary w e sig b k c)
    (b0 : userMappedByte c.cpu.external c.cpu.RIP.toNat 0xb8 i)
    (b1 : userMappedByte c.cpu.external (c.cpu.RIP + 1).toNat 31 i)
    (b2 : userMappedByte c.cpu.external (c.cpu.RIP + 2).toNat 0 i)
    (b3 : userMappedByte c.cpu.external (c.cpu.RIP + 3).toNat 0 i)
    (b4 : userMappedByte c.cpu.external (c.cpu.RIP + 4).toNat 0 i) :
    let d := traceWith e sig b (k+1)
    let obs := obsWith e sig b k
    Transition w e sig b k c i d obs ∧ UserEdge w e sig b i k c d obs ∧
      AtUser w sig (k+1) i d ∧ d.cpu.RIP = c.cpu.RIP + 5 ∧ regRax d.cpu = 31 ∧
      (c.cpu.Debug_Single_Step_Trap_Detected = false → c.cpu.RFLAGS.extractLsb' 8 1 = 0 →
        d.cpu.Debug_Single_Step_Trap_Detected = false ∧ d.cpu.RFLAGS.extractLsb' 8 1 = 0) ∧
      ∀ va u, userMappedByte d.cpu.external va u i ↔ userMappedByte c.cpu.external va u i := by
  let a := raiseSignal (sig k) c
  let s := input e a
  let t := pidMove (fetchInput s)
  have raised := src.ready.toSource.raise (sig k)
  obtain ⟨dec,run⟩ := src.pidDecode p.boot.2.1 b0 b1 b2 b3 b4
  obtain ⟨chk,_,tr,user⟩ := src.linear (t := t) p pass dec run raised.slot.user.cpl
  obtain ⟨_,next,obs⟩ := tr.edge.actual p.atIndex p.covered
  obtain ⟨pc,ax,ss,tf⟩ := pidMove.finish s raised.msr
  have fields := (raised_fields (sig k) c).2.2.2.2.2
  rw [next,obs]
  refine ⟨tr,tr.userEdge p chk dev,user,pc.trans (congrArg (· + 5) fields.1),ax,?_,?_⟩
  · intro single zero
    have first : s.Debug_Single_Step_Trap_Detected = false := by
      unfold s a
      rcases sig k with _ | (_ | _) <;> exact single
    have clear : s.RFLAGS.extractLsb' 8 1 = 0 :=
      (congrArg (fun f => BitVec.extractLsb' 8 1 f) fields.2.2.2.2).trans zero
    exact ⟨ss.trans (pidMove.single _ first clear),tf.trans clear⟩
  · apply src.mapped p.boot.1 e (normalExit s t)
    unfold normalExit
    split <;> rfl

end Kernel.Proofs.Direct.UserRun
