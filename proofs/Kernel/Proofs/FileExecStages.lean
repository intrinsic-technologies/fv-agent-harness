import Kernel.Proofs.AssemblyExecInputDecision
import Kernel.Proofs.AssemblyExecLive
import Kernel.Proofs.ProcessFilesSurvive
import Kernel.Proofs.ProcessFilesOther

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Exec
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.ProcessRun (execStack)
open SlotModel.ProcessRun (ExecRoute)
open SlotModel.ProcessRun.ExecPre (AtArgv PreKept ExecFrame CallMem resetArgs AtRefusal
  InodeSource PreCheckS)
open SlotModel.ProcessRun.Family (CommitInput ExecProgress ExecReplyWords)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
set_option autoImplicit false
set_option maxRecDepth 8192

def Arguments (w : InitialWorld) (e : PlatformEnv) (i : Fin 16) (u : View)
    (c : PlatformState) : Prop :=
  SlotModel.Selected w e i c ∧ FlowCert.DmaBacked c.cpu.external ∧
  ∃ y, Matches y (view c) ∧ Frame (Resume.StableByte w) y.ram c.cpu.external ∧
    ∃ n t, n < 256 ∧ n ≠ 2 ∧ AtArgv u.regs t y ∧
      memLoad t 0x123fedc 32 = BitVec.ofNat 32 n ∧
      Frame PreKept (execStack u.regs u.ram) t ∧ ExecFrame u.regs u.ram (resetArgs t) ∧
      CallMem i (resetArgs t) ∧ ∀ j, j < 8 → (peek (resetArgs t) (0x123fec0 + bump j)).isSome

def Decision (w : InitialWorld) (e : PlatformEnv) (i : Fin 16) (u : View) :
    Resume.Post := fun _ c =>
  SlotModel.Selected w e i c ∧ FlowCert.DmaBacked c.cpu.external ∧
    ((∃ z v, Matches z (view c) ∧ AtRefusal u.regs v z ∧
        v ≠ KernelObjects.Dispatch.kBlock ∧ v.msb = true ∧
        Frame PreKept (execStack u.regs u.ram) z.ram) ∨
      SlotModel.ProcessRun.ExecPre.Ready i u.regs (view c).ram (view c) ∧
      (∃ n, InodeSource (view c).ram n ∧ n ≠ 2) ∧
      Frame PreKept (execStack u.regs u.ram) (view c).ram)

def Validate : Prop :=
  ∀ {w e sig i a u k} {c : PlatformState}, valid w → EnvValid c6iMetalLayout e → SlotModel.KernelHandler w e sig →
    i ≠ 0 → ExecRoute i (view a) u → FsRun.RuntimeTables w u.ram →
    restricted w c.cpu.external → Direct.HighCopy.PoolBacked c.cpu.external →
    Arguments w e i u c → ∃ cost, Ordinary.Cost e sig
      (fun t x y o => PreCheckS i w e sig t x y o ∧ Frame FsRun.Metadata x.cpu.external y.cpu.external)
      cost k c (fun t d => Decision w e i u t d ∧
        Frame c6iMetalLayout.ramfsPool.contains c.cpu.external d.cpu.external)

def Commit : Prop :=
  ∀ {w e sig b j i n ip m a l}, PhysicalEntry LiveQueueVisits w e sig b j i →
    IssuedCall w e sig b j i n ip → (regRax (traceWith e sig b j).cpu).toNat = 23 →
    j < m → CommitInput w e sig b j i ip m a → ExecProgress w e sig b j i m a →
    i ≠ 0 → (∃ num, InodeSource a.cpu.external num ∧ num ≠ 2) → ExecReplyWords i a.cpu.external →
    CoveredPrefix e sig b l → m ≤ l →
    ((traceWith e sig b l).cpu.CPL = 3 ∨ (traceWith e sig b l).cpu.RIP = 0x200cae) →
    ∃ t, m ≤ t ∧ t ≤ l ∧
      (∀ u, m ≤ u → u < t →
        (traceWith e sig b u).cpu.CPL = 0 ∧ (traceWith e sig b u).cpu.RIP ≠ 0x200cae) ∧
      (traceWith e sig b t).cpu.CPL = 0 ∧ (traceWith e sig b t).cpu.RIP = 0x200cae ∧
      (traceWith e sig b t).cpu.GPR[0] = 0 ∧
      Survive a.cpu.external (traceWith e sig b t).cpu.external ∧
      Frame c6iMetalLayout.ramfsPool.contains a.cpu.external (traceWith e sig b t).cpu.external ∧
      ((traceWith e sig b l).cpu.CPL = 3 →
        ∃ r x, t < r ∧ r ≤ l ∧ traceWith e sig b r = x ∧
          ((Assembly.Slice.ExecFreshReady w e sig b i r x ∧
            Frame (UserState.Reads i) (traceWith e sig b t).cpu.external x.cpu.external) ∨
            ¬ Transport.live Direct.ProcessRun.lm x i))

end Kernel.Proofs.Direct.ProcessFiles.Exec
