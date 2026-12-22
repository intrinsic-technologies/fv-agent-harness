import Kernel.Proofs.UserInstrX87OddD9Trans

namespace Kernel.Proofs.Direct.UserInstr.X87Odd
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open Fx
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

theorem PUniform.callOf {β : Type} {C : BusCpu → Runtime.PartialResult Empty β} {v : β}
    (hv : ∀ s, ExceptT.run (C s) = some (.ok v)) :
    PUniform (get >>= fun s => Runtime.liftPartialNoSourceException (liftM (C s)) : PAction β) := by
  refine ⟨Pure.pure v,fun st => ?_,Uniform.pure v⟩
  change (Runtime.liftPartialNoSourceException (liftM (C st))).run st = _
  rw [show C st = ExceptT.mk (some (.ok v)) from hv st]
  rfl

theorem Uniform.c2 : Uniform (FP87_Status.C2 : Action _) :=
  Uniform.read (v := fun s => Runtime.BitSlice.get s.FP87_Status 10 1) (fun _ => rfl)
    (fun _ _ => rfl)

theorem Uniform.pi : Uniform (FP87.Pi : Action _) := by
  unfold FP87.Pi
  refine Uniform.roundMode.bind (fun _ => ?_)
  repeat' first
    | exact Uniform.closed ⟨_,fun _ => rfl⟩
    | dsimp only
    | split

variable [inst : Bindings]

def SinTotal (inst : Bindings) : Prop :=
  ∀ (x : F80_Type), ∃ v, ∀ s : BusCpu,
    ExceptT.run ((Emulate_FSIN.Binding.call (σ := Uart.Bus) x).run s) = some (.ok v)

theorem sinTotal {i : Fin 16} {s : BusCpu} (d : DecoderState inst i s) : SinTotal inst := by
  obtain ⟨e,a,env,rfl⟩ := d.platform
  exact env.2.2.1.2.2.2.1

theorem PUniform.sin (hb : SinTotal inst) (x : F80_Type) :
    PUniform (Emulate_FSIN x : PAction _) := by
  obtain ⟨v,hv⟩ := hb x
  unfold Emulate_FSIN
  exact PUniform.callOf hv

def CosTotal (inst : Bindings) : Prop :=
  ∀ (x : F80_Type), ∃ v, ∀ s : BusCpu,
    ExceptT.run ((Emulate_FCOS.Binding.call (σ := Uart.Bus) x).run s) = some (.ok v)

theorem cosTotal {i : Fin 16} {s : BusCpu} (d : DecoderState inst i s) : CosTotal inst := by
  obtain ⟨e,a,env,rfl⟩ := d.platform
  exact env.2.2.1.2.2.2.2.1

theorem PUniform.cos (hb : CosTotal inst) (x : F80_Type) :
    PUniform (Emulate_FCOS x : PAction _) := by
  obtain ⟨v,hv⟩ := hb x
  unfold Emulate_FCOS
  exact PUniform.callOf hv

def SinCosTotal (inst : Bindings) : Prop :=
  ∀ (x : F80_Type), ∃ v, ∀ s : BusCpu,
    ExceptT.run ((Emulate_FSINCOS.Binding.call (σ := Uart.Bus) x).run s) = some (.ok v)

theorem sincosTotal {i : Fin 16} {s : BusCpu} (d : DecoderState inst i s) : SinCosTotal inst := by
  obtain ⟨e,a,env,rfl⟩ := d.platform
  exact env.2.2.1.2.2.2.2.2.1

theorem PUniform.sincos (hb : SinCosTotal inst) (x : F80_Type) :
    PUniform (Emulate_FSINCOS x : PAction _) := by
  obtain ⟨v,hv⟩ := hb x
  unfold Emulate_FSINCOS
  exact PUniform.callOf hv

def TanTotal (inst : Bindings) : Prop :=
  ∀ (x : F80_Type), ∃ v, ∀ s : BusCpu,
    ExceptT.run ((Emulate_FPTAN.Binding.call (σ := Uart.Bus) x).run s) = some (.ok v)

theorem tanTotal {i : Fin 16} {s : BusCpu} (d : DecoderState inst i s) : TanTotal inst := by
  obtain ⟨e,a,env,rfl⟩ := d.platform
  exact env.2.2.1.2.2.2.2.2.2.1

theorem PUniform.tan (hb : TanTotal inst) (x : F80_Type) :
    PUniform (Emulate_FPTAN x : PAction _) := by
  obtain ⟨v,hv⟩ := hb x
  unfold Emulate_FPTAN
  exact PUniform.callOf hv

set_option hygiene false in
local macro "p_rest" : tactic => `(tactic| (
  (try unfold FP87_Status.setSF)
  (try unfold FP87_Status.setC0)
  (try unfold FP87_Status.setC1)
  (try unfold FP87_Status.setC2)
  (try unfold FP87_Status.setC3)
  repeat' first
  | with_reducible refine PUniform.total ?_
  | (with_reducible refine PUniform.getThen _ (fun _ _ => ?_) (fun _ => ?_)); rfl
  | with_reducible refine PUniform.bind ?_ (fun _ => ?_)
  | with_reducible refine PUniform.ite _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible exact PUniform.pure _
  | exact PUniform.exp2m1 (exp2m1Total d) _
  | exact PUniform.sin (sinTotal d) _
  | exact PUniform.cos (cosTotal d) _
  | exact PUniform.sincos (sincosTotal d) _
  | exact PUniform.tan (tanTotal d) _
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
local macro "p_form" : tactic => `(tactic| (
  simp only [classify_eq,pliftM_ok_bind]
  apply PSets.guard c
  refine (PUniform.total Uniform.checkPending).thenPSets (fun _ => ?_)
  first
  | refine (PUniform.total (Uniform.readSTi 0 (by decide))).thenPSets (fun _ => ?_)
  | refine (PUniform.total (Uniform.st 0 (by decide))).thenPSets (fun _ => ?_)
  try first
    | refine (PUniform.total (Uniform.readSTi 1 (by decide))).thenPSets (fun _ => ?_)
    | refine (PUniform.total (Uniform.st 1 (by decide))).thenPSets (fun _ => ?_)
  refine (PSets.next ip).thenPUniform (fun _ => ?_)
  p_rest))

variable {i : Fin 16} {s : BusCpu}

theorem PSets.fsin (d : DecoderState inst i s) (env : Walk.PlatformControls inst) (ip : Addr)
    (c : Instruction_Context) (m : BitVec 2) (r b : BitVec 3) (op : BitVec 8) :
    PSets ip (Instructions.FSIN ip c m r b op) := by
  unfold Instructions.FSIN Instructions.Operations.FSIN FP87.Sin
  p_form

theorem PSets.fcos (d : DecoderState inst i s) (env : Walk.PlatformControls inst) (ip : Addr)
    (c : Instruction_Context) (m : BitVec 2) (r b : BitVec 3) (op : BitVec 8) :
    PSets ip (Instructions.FCOS ip c m r b op) := by
  unfold Instructions.FCOS Instructions.Operations.FCOS FP87.Cos
  p_form

theorem PSets.fsincos (d : DecoderState inst i s) (env : Walk.PlatformControls inst) (ip : Addr)
    (c : Instruction_Context) (m : BitVec 2) (r b : BitVec 3) (op : BitVec 8) :
    PSets ip (Instructions.FSINCOS ip c m r b op) := by
  unfold Instructions.FSINCOS Instructions.Operations.FSINCOS FP87.Sin_Cos
  p_form

theorem PSets.fptan (d : DecoderState inst i s) (env : Walk.PlatformControls inst) (ip : Addr)
    (c : Instruction_Context) (m : BitVec 2) (r b : BitVec 3) (op : BitVec 8) :
    PSets ip (Instructions.FPTAN ip c m r b op) := by
  unfold Instructions.FPTAN Instructions.Operations.FPTAN FP87.Tan
  p_form

end Kernel.Proofs.Direct.UserInstr.X87Odd
