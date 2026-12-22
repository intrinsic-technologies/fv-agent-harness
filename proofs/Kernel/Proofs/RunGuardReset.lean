import Kernel.Proofs.RunGuardFirst
import Kernel.Proofs.PortCodecTicks
import Kernel.Proofs.FlowCertAssemblyReset
import Kernel.Proofs.RegistryPCFirstCut

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Elf
open Kernel.Spec.Guarantees.Definitions EntryRestore.Handoff

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a x y : PlatformState} {i j k : Nat} {up : Bool}

theorem FirstStop.ofLaunch (hb : Booted pin w e b)
    (out : Registry.FirstLaunch w e sig b up i a k x) :
    Assembly.Chosen FirstStop w e sig b k x := by
  have low : (bump (elfEntry w.elfTools)).toNat < 2^47 :=
    RoleLoader.Role.entryLow .tools hb.1
  exact ⟨out.user,out.initial,⟨out.owner,out.mode,_,_,out.tools,low,by decide⟩,
    up,_,_,out.result,out.device⟩

structure ResetAt (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (x : PlatformState) : Prop where
  early : Span e sig (PortCodec.KernelEarly w e sig) 0 b k x
  state : traceWith e sig b k = x
  covered : CoveredPrefix e sig b k
  post : PortCodec.AtResetPC w e sig b k x
  tables : UserRun.TableFrame b x
  serial : NicExec.Serial w e sig b k x

theorem ResetAt.ticks (h : ResetAt w e sig b k x) :
    Span e sig (Assembly.Tick w e sig b) 0 b k x :=
  h.early.map fun _ _ _ _ _ step => step.tick

theorem ResetAt.cases (h : ResetAt w e sig b k x) :
    (∃ u d, NicExec.AdminStart w e sig u d k x) ∨
    (∃ p l c n y d, Ramfs.Returned w e sig b p l c ∧ Response w e sig b l c n y ∧
      BootPair.ResetOrReport w e sig b l c n y k x ∧ StringStep c x ∧
      NicExec.AtReport w e sig b d c.cpu.GPR false (NicExec.failureCode (view d)) k x ∧
      x.nic.dev = NicAdmin.ResetPhase.resetting.device) := by
  obtain ⟨⟨p,l,c,n,y,ret,out,post,str⟩,_,_,_,_,_,_,offline⟩ := h.post
  rcases (FlowCert.resetCases post).2 with ⟨_,admin⟩ | ⟨d,report⟩
  · exact .inl admin
  exact .inr ⟨p,l,c,n,y,d,ret,out,post,str,report,offline report.pc⟩

end Kernel.Proofs.Direct.RunGuardCold
