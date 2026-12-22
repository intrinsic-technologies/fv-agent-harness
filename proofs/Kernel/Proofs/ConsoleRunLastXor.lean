import Kernel.Proofs.ConsoleRunMask
import Kernel.Proofs.EntryRestoreRepTiming

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console.Payload
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions EntryRestore EntryRestore.Rep Borrow NicExec
open Kernel.Proofs.Registry
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {x : View} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i j k : Nat} {o : StepObs}

structure BeforeLast (x y : View) : Prop where
  pc : y.pc = 0x208c47
  ram : y.ram = x.ram
  regs : Vector.set y.regs 0 0 = wiped x.regs
  control : clearStatusFlags y.flags = clearStatusFlags x.flags

omit [Kernel.Proofs.NetworkConfig] in
theorem clearEight (pc : x.pc = 0x208c33) : GuardCert 8 x (BeforeLast x) := by
  apply GuardCert.atPc pc
  guard_step ip208c33 with []
  guard_step ip208c35 with []
  guard_step ip208c37 with []
  guard_step ip208c39 with []
  guard_step ip208c3b with [PrepCert.Form.xor32X]
  guard_step ip208c3e with [PrepCert.Form.xor32X]
  guard_step ip208c41 with [PrepCert.Form.xor32X]
  guard_step ip208c44 with [PrepCert.Form.xor32X]
  apply GuardCert.done
  refine ⟨rfl,rfl,rfl,?_⟩
  simp only [clearStatusFlags_store]

def lastAF (e : PlatformEnv) (sig : SignalSchedule) (k : Nat) (a : PlatformState) : Bool :=
  oracleBit (reading e sig (Form.xor32 0xc0) k a).oracle

theorem lastEffect (wit : Live.Witness w e sig 0x208c47 (Form.xor32 0xc0) k a c o)
    (mt : Matches (view b) (view a)) :
    c.cpu.RIP = 0x208c49 ∧ c.cpu.GPR = Vector.set b.cpu.GPR 0 0 ∧
    c.cpu.RFLAGS = (wipeFlags (lastAF e sig k a)).store (clearStatusFlags b.cpu.RFLAGS) := by
  have out := wit.resultFrom ip208c47 mt trivial
  have pc : c.cpu.RIP = a.cpu.RIP + 2 := wit.result.pc
  refine ⟨by rw [pc,wit.ip]; rfl,?_,?_⟩
  · let v := b.cpu.GPR[0].setWidth 32
    have zero : (xorSpec (lastAF e sig k a) v v).1.setWidth 64 = 0 := by
      simp [xorSpec]
    exact out.regs.trans (congrArg (fun z : Addr => Vector.set b.cpu.GPR 0 z) zero)
  · exact out.flags.trans (wipe_alu (b.cpu.GPR[0].setWidth 32) (lastAF e sig k a) b.cpu.RFLAGS)

structure Last (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (b : PlatformState) (j : Nat) (c : PlatformState) : Prop where
  ready : Live.Ready w e c
  clear : ¬ Resume.Pending c
  timing : Wipe.Timing sig i (Resume.Pending b) 1 j
  frame : Frame (Resume.StableByte w) b.cpu.external c.cpu.external
  retired : ∃ k a o, i ≤ k ∧ j = k+1 ∧ Span e sig (PC.protect (Guarded w e sig)) i b k a ∧
    Matches (view b) (view a) ∧ Live.Witness w e sig 0x208c47 (Form.xor32 0xc0) k a c o

theorem lastPlan (he : EnvValid c6iMetalLayout e) (pre : Live.Ready w e b)
    (ip : b.cpu.RIP = 0x208c47) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 1 i b (Last w e sig i b) := by
  refine Live.single (G := Resume.Eligible sig)
    (I := fun k a => Live.Ready w e a ∧ Matches (view b) (view a) ∧
      Frame (Resume.StableByte w) b.cpu.external a.cpu.external ∧
      ∀ stop, Wipe.Timing sig k (Resume.Pending a) 1 stop →
        Wipe.Timing sig i (Resume.Pending b) 1 stop)
    ⟨pre,.refl _,.refl _,fun _ time => time⟩ ?_ ?_
  · rintro k a le path ⟨ha,mt,fr,time⟩ blocked
    have raised := ha.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) a) :=
      fun hit => blocked ⟨hit,raised.cpu.free,raised.cpu.run.movss⟩
    have here : a.cpu.RIP = 0x208c47 := mt.pc.trans ip
    obtain ⟨c,o,wit,post,carry⟩ := Live.measure ha ip208c47 here trivial clear
    have chk := guardedIssue ip208c47 wit mt trivial (fun _ => .nil)
    have skip : PC.skip a := by unfold PC.skip; rw [here]; decide
    exact ⟨c,o,wit.edge,⟨chk,skip⟩,
      ⟨post,fun hit => clear (carry hit),time _ (.ordinary clear carry .done),
        stableResult ip208c47 wit mt trivial fr,k,a,o,le,rfl,path,mt,wit⟩,carry⟩
  · rintro k a _ _ ⟨ha,mt,fr,time⟩ go
    have here : a.cpu.RIP = 0x208c47 := mt.pc.trans ip
    obtain ⟨d,c,o,r,t⟩ := Nmi.liveRoundTripWitness ha.cpu.world he ha.cpu ha.context
      (here.symm ▸ ip208c47.bytes.1) ha.precise ha.dma ha.bar go
    have skip : PC.skip a := by unfold PC.skip; rw [here]; decide
    exact ⟨_,c,PC.detour t.trip skip ⟨.enter ha t,.enter t.trip.delivery⟩
        ⟨.leave t,.leave t.trip.restore⟩,
      ⟨ha.resume t,mt.trans (Live.resumeMatches t),fr.trans t.trip.restore.frame,
        fun stop next => time stop (.interrupt go t.pending next (by decide))⟩,t.consumes⟩

end Kernel.Proofs.Direct.Console.Payload

namespace Kernel.Proofs.Registry.PC
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
registry_mixed Console.Payload.clearEight
end Kernel.Proofs.Registry.PC
