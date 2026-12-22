import Kernel.Proofs.ProcessPipeCallHead

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.PrepCopy Kernel.Proofs.Direct.SlotModel.PrepCopyPipe
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop} {K : Addr → Prop}
  {J : Addr → UInt8 → Prop} {x : View} {j n : Nat}
  {b a start : PlatformState} {p : Fin 16}

theorem consumeRowsFrom (avoid : ReadAvoid K p)
    (handler : Trap.Handler w e sig) (safe : Direct.HighCert.Protects w J)
    (cur : ReadCursor w e sig b start j x a) (ip : x.pc = 0x20264f)
    (reg : x.regs[12] = Pipe.countAddr p) (len : x.regs[3] = bump n)
    (pos : 0 < n) (cap : n ≤ 4096) (le : n ≤ (Pipe.count x.ram p).toNat) :
    Resume.PlanCost e sig (ConsumeCheck C K J w e sig b p) 6 j a
      (fun t c => ∃ y, ReadCursor w e sig b start t y c ∧ Pipe.ConsumePost p n x y) := by
  refine Resume.PlanCost.bind (m := 3) (headValuePlan avoid handler safe cur ip reg len) ?_
  rintro u d ⟨z,here,hz⟩
  have reg' := (hz.regs 12 (by decide) (by decide)).trans reg
  have len' := (hz.regs 3 (by decide) (by decide)).trans len
  refine Resume.PlanCost.bind (m := 1) (pairRows avoid handler safe here.actual here.covered
    here.atStore hz.pc reg' (by rw [hz.ram]; exact hz.value) len' pos cap
    (by rw [hz.ram]; exact le)) ?_
  rintro l f ⟨⟨v,atV,pc,regs,ram⟩,actual,covered⟩
  have jump : (Direct.Form.jmp32 0x92).guard v := by
    change (v.pc + 5 + (0x92#32).signExtend 64).toNat < 2^30
    rw [pc]
    decide
  have view : ReadCursor w e sig b start l v f := ⟨atV,actual,covered⟩
  refine (silentRead (C := C) avoid handler safe ip202664
    (StackCopy.tame_auto ip202664 rfl StackCopy.mxField_rfl)
    (by decide) (by decide) view pc jump (fun _ => rfl)).weaken ?_
  rintro t c ⟨sample,last⟩
  have same : v.ram = Pipe.consumeRam p n x.ram := by rw [ram,hz.ram]
  refine ⟨_,last,?_,?_,same,?_,?_⟩
  · change v.pc + 5 + (0x92#32).signExtend 64 = _
    rw [pc]
    decide
  · change KeepsRegs [0] x.regs v.regs
    rw [regs]
    exact hz.regs
  · change Frame _ x.ram v.ram
    rw [same]
    exact Pipe.consume_frame _ _ _
  intro q hq
  change (peek v.ram q).isSome
  rw [same]
  exact memStore_isSome _ _ _ _ (memStore_isSome _ _ _ _ hq)

theorem consumeRows (avoid : ReadAvoid K p)
    (handler : Trap.Handler w e sig) (safe : Direct.HighCert.Protects w J)
    (atA : traceWith e sig b j = a) (cov : CoveredPrefix e sig b j)
    (ready : HighCert.Ready w e a) (seg : Trap.Segments a)
    (same : HighCert.Matches (fun _ => False) x (view a))
    (fr : Frame (Resume.StableByte w) x.ram a.cpu.external)
    (kc : Direct.SysTransition.kernelCode a.cpu.CS)
    (ip : x.pc = 0x20264f) (reg : x.regs[12] = Pipe.countAddr p) (len : x.regs[3] = bump n)
    (pos : 0 < n) (cap : n ≤ 4096) (le : n ≤ (Pipe.count x.ram p).toNat) :
    Resume.PlanCost e sig (ConsumeCheck C K J w e sig b p) 6 j a
      (fun t c => HighCert.TrapResult (fun _ => False) w e a (Pipe.ConsumePost p n x) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS ∧ traceWith e sig b t = c ∧ CoveredPrefix e sig b t) := by
  have cur : ReadCursor w e sig b a j x a :=
    ⟨⟨ready,seg,.refl _,.refl _,.refl _,fun _ h => h,same,fr,kc⟩,atA,cov⟩
  refine (consumeRowsFrom (C := C) avoid handler safe cur ip reg len pos cap le).weaken ?_
  rintro t c ⟨y,⟨h,atC,cov'⟩,post⟩
  exact ⟨⟨h.ready,h.seg,h.kept,h.data,h.caches,h.backing,y,post,h.same,h.frame⟩,h.code,atC,cov'⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
