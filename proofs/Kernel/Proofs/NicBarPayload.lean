import Kernel.Proofs.EntryRestoreNicLinkTail
import Kernel.Proofs.NicBarObservation
import Kernel.Proofs.NicExecGuard

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.Platform Kernel.Proofs.Checked.Execution Kernel.Spec.World Kernel.Spec.Guarantees
open Kernel.Spec.Statement
open scoped X86.Machine.Hardware
open EntryRestore.Nic.Link (Tail masked bit slot Output)
open NicExec (GuardCert Guarded SafeJournal)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure PayloadStore (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (store join : Addr) (i : Nat) (x : PlatformState) (j : Nat) (y : PlatformState) : Prop where
  ready : Live.Ready w e y
  pc : y.cpu.RIP = join
  regs : y.cpu.GPR = masked x.cpu.GPR
  stable : Frame (Resume.StableByte w)
    (memStore x.cpu.external 0x123ffa4 (bit x.cpu.GPR)) y.cpu.external
  last : ∃ k z o, i < k ∧ j = k+1 ∧ Span e sig (Guarded w e sig) i x k z ∧
    Edge e sig k z y o ∧ z.cpu.CPL = 0 ∧ z.cpu.RIP = (store+3 : Addr) ∧ z.cpu.GPR = masked x.cpu.GPR

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {i j k p : Nat} {v : View}
  {store join test more stop : Addr} {op : UInt8} {d : BitVec 8}

theorem PayloadStore.read (out : PayloadStore w e sig store join i x j y) :
    memLoad y.cpu.external 0x123ffa4 32 = bit x.cpu.GPR := by
  have hit : Inside Inputs 0x123ffa4 4 := by direct_guard []
  have fr : Frame Inputs (memStore x.cpu.external 0x123ffa4 (bit x.cpu.GPR)) y.cpu.external :=
    out.stable.mono fun _ hp => Inputs.stable out.ready.cpu.world hp
  exact (fr.load (n := 32) hit).trans (read_back _ _ _ (by decide) (by decide))

theorem PayloadStore.consumed (out : PayloadStore w e sig store join i x j y)
    (actual : traceWith e sig b i = x) (cov : CoveredPrefix e sig b i)
    (site : (store = 0x20925b ∧ join = 0x209261 ∧ x.cpu.GPR[3].toNat = p) ∨
      (store = 0x2093a3 ∧ join = 0x2093a9 ∧ x.cpu.GPR[0].toNat = p))
    (base : x.cpu.GPR[15] = BitVec.ofNat 64 enaAenqBase)
    (index : x.cpu.GPR[7].toNat = 64 * (p%16)) (up : bit x.cpu.GPR = 1) :
    ∃ t, i < t ∧ j = t+1 ∧ Consumed (traceWith e sig b) t p := by
  obtain ⟨t,a,o,lt,rfl,path,edge,priv,ip,regs⟩ := out.last
  obtain ⟨covered,atT,_⟩ := path.traced actual cov
  have next := (edge.actual atT covered).2.1
  refine ⟨t,lt,rfl,?_,?_,?_,?_,?_⟩
  · rw [atT]
    exact priv
  · rw [atT,next]
    rcases site with ⟨rfl,rfl,count⟩|⟨rfl,rfl,count⟩
    · exact .inl ⟨ip,out.pc,by simp [regRbx,regs,masked,count]⟩
    · exact .inr ⟨ip,out.pc,by simp [regRax,regs,masked,count]⟩
  · simp [atT,regR15,regs,masked,base]
  · simp [atT,regRdi,regs,masked,index]
  · rw [atT,regRdx,regs,masked,Vector.getElem_set_self,up]
    rfl

end Kernel.Proofs.Direct.NicBar
