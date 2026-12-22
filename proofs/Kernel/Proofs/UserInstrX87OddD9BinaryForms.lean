import Kernel.Proofs.UserInstrX87OddD9Binary

namespace Kernel.Proofs.Direct.UserInstr.X87Odd
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open Fx
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

variable [inst : Bindings]

set_option hygiene false in
local macro "p_rest" : tactic => `(tactic| (
  (try unfold FP87_Status.setSF)
  (try unfold FP87_Status.setC0)
  (try unfold FP87_Status.setC1)
  (try unfold FP87_Status.setC2)
  (try unfold FP87_Status.setC3)
  repeat' first
  | with_reducible refine PUniform.total ?_
  | with_reducible exact PUniform.atanAll d _ _
  | with_reducible exact PUniform.mulLog2All d _ _
  | with_reducible exact PUniform.mulLog2p1All d _ _
  | (with_reducible refine PUniform.getThen _ (fun _ _ => ?_) (fun _ => ?_)); rfl
  | with_reducible refine PUniform.bind ?_ (fun _ => ?_)
  | with_reducible refine PUniform.ite _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible exact PUniform.pure _
  | exact PUniform.exp2m1 (exp2m1Total d) _
  | exact PUniform.sin (sinTotal d) _
  | exact PUniform.cos (cosTotal d) _
  | exact PUniform.sincos (sincosTotal d) _
  | exact PUniform.tan (tanTotal d) _
  | exact PUniform.atan2 (atan2Total d) _ _
  | exact PUniform.mulLog2 (mulLog2Total d) _ _
  | exact PUniform.mulLog2p1 (mulLog2p1Total d) _ _
  | (refine PUniform.lift (quietOk _ (.inl ?_)); assumption)
  | (refine PUniform.lift (quietOk _ (.inr ?_)); assumption)
  | exact PUniform.readOf _ (by decide)
  | exact PUniform.lift ⟨_,rfl⟩
  | with_reducible exact Uniform.recordAny env _ _
  | exact Uniform.info env _ _ false _ _ (fun h => nomatch h)
  | (with_reducible refine Uniform.getThen _ (fun _ _ => ?_) (fun _ => ?_)); rfl
  | with_reducible refine Uniform.bind ?_ (fun _ => ?_)
  | with_reducible refine Uniform.ite _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible exact Uniform.pure _
  | with_reducible exact Uniform.pop
  | with_reducible exact Uniform.push
  | with_reducible exact Uniform.fswBit _ _
  | with_reducible exact Uniform.process _
  | with_reducible exact Uniform.unspecified _ (by decide)
  | with_reducible exact Uniform.writeSTi 0 (by decide) _
  | with_reducible exact Uniform.writeSTi 1 (by decide) _
  | with_reducible exact Uniform.empty 0 (by decide)
  | with_reducible exact Uniform.empty 1 (by decide)
  | with_reducible exact Uniform.empty 7 (by decide)
  | with_reducible exact Uniform.unmasked _
  | with_reducible exact Uniform.zeroOk (by decide)
  | with_reducible exact Uniform.dmRead
  | with_reducible exact Uniform.roundMode
  | with_reducible exact Uniform.pi
  | with_reducible exact Uniform.c2
  | dsimp only
  | split))

set_option hygiene false in
local macro "p_form2" : tactic => `(tactic| (
  apply PSets.guard c
  refine (PUniform.total Uniform.checkPending).thenPSets (fun _ => ?_)
  first
  | refine (PUniform.total (Uniform.readSTi 0 (by decide))).thenPSets (fun _ => ?_)
  | refine (PUniform.total (Uniform.st 0 (by decide))).thenPSets (fun _ => ?_)
  first
  | refine (PUniform.total (Uniform.readSTi 1 (by decide))).thenPSets (fun _ => ?_)
  | refine (PUniform.total (Uniform.st 1 (by decide))).thenPSets (fun _ => ?_)
  refine (PSets.next ip).thenPUniform (fun _ => ?_)
  p_rest))

variable {i : Fin 16} {s : BusCpu}

theorem PSets.fpatan (d : DecoderState inst i s) (env : Walk.PlatformControls inst) (ip : Addr)
    (c : Instruction_Context) (m : BitVec 2) (r b : BitVec 3) (op : BitVec 8) :
    PSets ip (Instructions.FPATAN ip c m r b op) := by
  unfold Instructions.FPATAN Instructions.Operations.FPATAN
  p_form2

theorem PSets.fyl2x (d : DecoderState inst i s) (env : Walk.PlatformControls inst) (ip : Addr)
    (c : Instruction_Context) (m : BitVec 2) (r b : BitVec 3) (op : BitVec 8) :
    PSets ip (Instructions.FYL2X ip c m r b op) := by
  unfold Instructions.FYL2X Instructions.Operations.FYL2X
  p_form2

theorem PSets.fyl2xp1 (d : DecoderState inst i s) (env : Walk.PlatformControls inst) (ip : Addr)
    (c : Instruction_Context) (m : BitVec 2) (r b : BitVec 3) (op : BitVec 8) :
    PSets ip (Instructions.FYL2XP1 ip c m r b op) := by
  unfold Instructions.FYL2XP1 Instructions.Operations.FYL2XP1
  p_form2

end Kernel.Proofs.Direct.UserInstr.X87Odd
