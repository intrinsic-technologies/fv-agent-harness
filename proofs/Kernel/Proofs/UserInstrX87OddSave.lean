import Kernel.Proofs.UserInstrX87OddRestore
import Kernel.Proofs.FxStateUserInstrInfo
import Kernel.Proofs.FxStateUserInstrStatus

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

theorem Uniform.fcsDeprecation (env : Walk.PlatformControls inst) :
    Uniform (CPUID_FCS_FDS_DEPRECATION : Action Bool) := by
  intro s _
  obtain ⟨v,report⟩ := env.features s CPUID_FCS_FDS_DEPRECATION_Encoding
  refine ⟨_,_,.done v (.refl s),?_⟩
  intro z
  have r := reportsCPUFeature_of_sameControls (s := s) (t := overlay s z)
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ report
  unfold CPUID_FCS_FDS_DEPRECATION
  exact readCPUIDFeature_run r

omit inst in
theorem Uniform.ignoreConfig {cfg : Config.Value.Feature_Ingore_FCS_FDS_Deprecation} :
    Uniform (liftM (@Config.Read.Feature_Ingore_FCS_FDS_Deprecation cfg X86.Exception) :
      Action Bool) :=
  Uniform.value (v := cfg.value) (fun _ => rfl)

variable {i : Fin 16} {s : BusCpu} {esc keep : Bool} {c : Instruction_Context}
  {ip : Addr} {x : BitVec 8} {n j : Nat} {op : Opcode i s esc c ip x n j keep} {α : Type}

theorem Run.getThen {f : BusCpu → Action α} (same : ∀ X w, f (assign w X) = f X)
    (hf : ∀ X, Run op (f X)) : Run op (get >>= f) := by
  intro t e k st g cont
  refine hf t t e k ?_ g cont
  intro z v
  rw [st z v,bind_assoc]
  change some ((f (assign (e.apply z) t) >>= k).run (assign (e.apply z) t)) = _
  rw [same]

theorem Run.writableAt (d : DecoderState inst i s) {seg : Segment} {off addr : Addr} {M : Int}
    (hs : UserAccess.SegmentOK seg off addr) (h : 0 ≤ M) (w : UserAccess.Width M.toNat) :
    Run op (Check_Logical_Address_Is_Writable seg off M .Normal_Alignment) := by
  obtain ⟨N,rfl⟩ := Int.eq_ofNat_of_zero_le h
  exact Run.writable d hs w

theorem Run.writeAt (d : DecoderState inst i s) {seg : Segment} {off addr : Addr} {M : Int}
    {val : Runtime.Bits M} (hs : UserAccess.SegmentOK seg off addr) (h : 0 ≤ M)
    (w : UserAccess.Width M.toNat) :
    Run op (Logical_Mem_Write (size := M) seg off val .Normal_Alignment false false
      .Memory_Type_Unknown false) := by
  obtain ⟨N,rfl⟩ := Int.eq_ofNat_of_zero_le h
  exact Run.write d hs w

set_option hygiene false in
local macro "save_loop" : tactic => `(tactic| (
  repeat' first
  | with_reducible refine Run.mode d ?_
  | with_reducible refine Run.itePos (by decide) ?_
  | with_reducible refine Run.iteNeg (by decide) ?_
  | (with_reducible refine Run.forIn _ (fun a ha b => ?_) _); have hb := FxState.in_loop ha
  | (with_reducible refine Run.getThen (fun _ _ => ?_) (fun _ => ?_)); rfl
  | with_reducible refine Run.bind ?_ (fun _ => ?_)
  | with_reducible refine Run.ite _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible exact Run.pure _
  | with_reducible exact Run.writableAt d (hs _).choose_spec (by decide) (by unfold UserAccess.Width; decide)
  | with_reducible exact Run.writeAt d (hs _).choose_spec (by decide) (by unfold UserAccess.Width; decide)
  | with_reducible exact Run.uniform d (Uniform.assertOk (by decide))
  | with_reducible exact Run.uniform d (Uniform.zeroOk (by decide))
  | with_reducible exact Run.uniform d (Uniform.allOnesOk (by decide))
  | with_reducible exact Run.uniform d (Uniform.fcsDeprecation d.hardware.machine.env)
  | with_reducible exact Run.uniform d (Uniform.liftOk ⟨_,rfl⟩)
  | with_reducible exact Run.uniform d Uniform.ignoreConfig
  | with_reducible exact Run.uniform d (Uniform.st _ (by omega))
  | ((with_reducible refine Run.uniform d (Uniform.modify _ ?_ ?_)) <;> intros <;> (first | rfl | exact ⟨rfl,rfl,.refl _,id⟩))
  | with_reducible exact Run.uniform d (Uniform.read (fun s => FxState.pack_run s) (fun _ _ => rfl))
  | with_reducible exact Run.uniform d (Uniform.read (fun s => FxState.expand_run s _) (fun _ _ => rfl))
  | dsimp only
  | split))

theorem Run.fnsave (d : DecoderState inst i s) (osz asz : Int) (ho : osz = 16 ∨ osz = 32 ∨ osz = 64)
    (ha : asz = 32 ∨ asz = 64) (seg : Segment) (ea : Addr)
    (hs : ∀ q, ∃ p, UserAccess.SegmentOK seg q p) :
    Run op (Instructions.Operations.FNSAVE osz asz seg ea) := by
  rcases ho with rfl|rfl|rfl <;> rcases ha with rfl|rfl <;>
    unfold Instructions.Operations.FNSAVE FP87.Store_Environment FP87_Tag_Word.assign
      FP87_Status.assign FP87_FIP.assign FP87_FCS.assign FP87_FOP.assign FP87_FDP.assign
      FP87_FDS.assign <;>
    save_loop

end Kernel.Proofs.Direct.UserInstr.X87Odd
