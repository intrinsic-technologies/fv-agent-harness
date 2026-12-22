import Kernel.Proofs.ChildDataReadPair

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ChildData.Measured
open Kernel.Proofs.Direct.ChildRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.PrepCopy
open Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.Direct.SlotModel.PrepCopyPipe
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {start a : PlatformState} {x : View} {n i j : Nat} {p : Fin 16}
  {J : Addr → UInt8 → Prop} {C : Prop} {K : Addr → Prop} {test : CopyGuard.Caller.Test}
  {pc : Addr} {op : Form}

private theorem quietRead {m : Ram}
    (avoid : ReadAvoid K p) (handler : Trap.Handler w e sig)
    (safe : Direct.HighCert.Protects w J)
    (outside : ∀ {t : Nat} {y : PlatformState}, StackCopy.awayEntries y.cpu.RIP = true →
      test e sig t y)
    (site : SlotModel.Site pc op) (tame : StackCopy.Tame pc op)
    (away : StackCopy.awayEntries pc = true) (ne : pc ≠ 0x20265b)
    (initial : AtStore (fun _ => False) w e start x a)
    (ip : x.pc = pc) (guard : op.guard x)
    (silent : ∀ v, (op.eval x v).write = .none)
    (after : ∀ v, StackCopy.awayEntries ((op.eval x v).apply x).pc = true) :
    CopyGuard.Caller.PlanCost test e sig (PairCheck C K J w e sig p j start m) 1 i a
      (fun _ c => ∃ v, AtStore (fun _ => False) w e start ((op.eval x v).apply x) c) := by
  refine CopyGuard.Caller.PlanCost.map
    (readOne (P := SingleStep m) (C := C) (j := j)
      (R := fun _ c => ∃ v, AtStore (fun _ => False) w e start ((op.eval x v).apply x) c)
      avoid handler safe outside site tame away after initial ip guard ?_ (fun irq => SingleStep.pause irq) ?_)
    (fun _ _ _ _ _ step => step)
  · intro v q z hit
    rw [silent] at hit
    exact (List.not_mem_nil hit).elim
  intro k d f r _ _ h post
  obtain ⟨_,_,_,pre,last⟩ := ProcessPipeCall.storeWitness h
  have zero : ((op.eval x (reading e sig op k d)).apply x).ram = x.ram := by
    change (op.eval x _).write.ram x.ram = _
    rw [silent]
    rfl
  rw [zero] at last
  have fr : Frame FsRun.Records d.cpu.external f.cpu.external :=
    fun q hq => (last q hq).trans (pre q hq).symm
  exact ⟨ReadFacts.silent fr (fun hit => ne ((h.same.pc.trans ip).symm.trans hit)),
    SingleStep.silent h silent,_,post⟩

private theorem computeHead (avoid : ReadAvoid K p)
    (handler : Trap.Handler w e sig) (safe : Direct.HighCert.Protects w J)
    (outside : ∀ {t : Nat} {y : PlatformState}, StackCopy.awayEntries y.cpu.RIP = true →
      test e sig t y)
    (initial : AtStore (fun _ => False) w e a x a)
    (ip : x.pc = 0x20264f) (reg : x.regs[12] = Pipe.countAddr p) (len : x.regs[3] = bump n) :
    CopyGuard.Caller.PlanCost test e sig (PairCheck C K J w e sig p j a x.ram) 3 j a
      (fun _ c => ∃ y, AtStore (fun _ => False) w e a y c ∧ HeadValue p n x y) := by
  let load := Direct.RandomRun.load32X 0x41 0 (.sib 12 none 0 (.d8 0xfc))
  have guard : load.guard x := by
    tame_regs [load,Direct.RandomRun.load32X,reg,Pipe.head_back]
    exact (Pipe.head_inside p).mono fun _ => SlotModel.Workspace.input
  refine CopyGuard.Caller.PlanCost.bind (m := 2) (quietRead avoid handler safe outside ip20264f
    (StackCopy.tame_auto ip20264f rfl StackCopy.mxField_rfl)
    (by decide) (by decide) initial ip guard (fun _ => rfl) ?_) ?_
  · intro v
    change StackCopy.awayEntries (x.pc+5) = true
    rw [ip]
    decide
  rintro l d ⟨v,loaded⟩
  let x₁ := (load.eval x v).apply x
  have pc₁ : x₁.pc = 0x202654 := by
    change x.pc + 5 = _
    rw [ip]
    rfl
  refine CopyGuard.Caller.PlanCost.bind (m := 1) (quietRead avoid handler safe outside ip202654
    (StackCopy.tame_auto ip202654 rfl StackCopy.mxField_rfl)
    (by decide) (by decide) loaded pc₁ trivial (fun _ => rfl) ?_) ?_
  · intro v
    change StackCopy.awayEntries (x₁.pc+2) = true
    rw [pc₁]
    decide
  rintro i f ⟨u,added⟩
  let x₂ := ((Direct.PrepMap.add32 0xd8).eval x₁ u).apply x₁
  have pc₂ : x₂.pc = 0x202656 := by
    change x₁.pc + 2 = _
    rw [pc₁]
    rfl
  refine CopyGuard.Caller.PlanCost.weaken (quietRead (C := C) avoid handler safe outside ip202656
    (StackCopy.tame_auto ip202656 rfl StackCopy.mxField_rfl)
    (by decide) (by decide) added pc₂ trivial (fun _ => rfl) ?_) ?_
  · intro v
    change StackCopy.awayEntries (x₂.pc+5) = true
    rw [pc₂]
    decide
  rintro t c ⟨r,afterMask⟩
  let y := ((Direct.PrepPci.andEax 0xfff).eval x₂ r).apply x₂
  refine ⟨y,afterMask,?_,?_,?_,rfl⟩
  · change x₂.pc + 5 = _
    rw [pc₂]
    rfl
  · intro i hi keep
    have ne : 0 ≠ i := fun h => keep (by simp [h])
    tame_regs [y,x₂,x₁,load,Direct.PrepPci.andEax,Direct.PrepMap.add32,
      Direct.RandomRun.load32X,ne]
  · tame_regs [y,x₂,x₁,load,Direct.PrepPci.andEax,Direct.PrepMap.add32,Direct.RandomRun.load32X,
      Pipe.and_value,Pipe.low32,Pipe.narrow,reg,len,Pipe.head_back,Pipe.newHead,Pipe.head]

theorem readCommit :
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {C : Prop} {K : Addr → Prop} {J : Addr → UInt8 → Prop} {x : View}
    {p : Fin 16} {j n : Nat} {a : PlatformState} {test : CopyGuard.Caller.Test},
    ReadAvoid K p → SlotModel.Trap.Handler w e sig → Direct.HighCert.Protects w J →
    SlotModel.HighCert.Ready w e a → SlotModel.Trap.Segments a →
    Direct.HighCert.Matches (fun _ => False) x (view a) →
    Frame (Resume.StableByte w) x.ram a.cpu.external →
    Direct.SysTransition.kernelCode a.cpu.CS → ConsumeEntry p n x →
    (∀ {k : Nat} {y : PlatformState}, SlotModel.StackCopy.awayEntries y.cpu.RIP = true →
      test e sig k y) →
    CopyGuard.Caller.PlanCost test e sig (PairCheck C K J w e sig p j a x.ram) 6 j a
      (fun _ c => SlotModel.HighCert.TrapResult (fun _ => False) w e a
        (Pipe.ConsumePost p n x) c ∧ Direct.SysTransition.kernelCode c.cpu.CS) := by
  intro w e sig C K J x p j n a test avoid handler safe ready seg same fr kc entry outside
  have initial : AtStore (fun _ => False) w e a x a :=
    ⟨ready,seg,.refl _,.refl _,.refl _,fun _ h => h,same,fr,kc⟩
  obtain ⟨ip,reg,len,pos,cap,le⟩ := entry
  have init := computeHead (C := C) (test := test) (j := j)
    avoid handler safe outside initial ip reg len
  refine CopyGuard.Caller.PlanCost.bind (m := 3) (CopyGuard.Caller.PlanCost.history init) ?_
  rintro u d ⟨pre,_,z,here,hz⟩
  have reg' := (hz.regs 12 (by decide) (by decide)).trans reg
  have len' := (hz.regs 3 (by decide) (by decide)).trans len
  have pair := readPair (C := C) (test := test) avoid handler safe outside pre here
    hz.pc reg' (by rw [hz.ram]; exact hz.value) len' pos cap (by rw [hz.ram]; exact le)
  rw [hz.ram] at pair
  refine CopyGuard.Caller.PlanCost.bind (m := 1) pair ?_
  rintro l f ⟨v,atV,pc,regs,ram⟩
  have jump : (Direct.Form.jmp32 0x92).guard v := by
    change (v.pc + 5 + (0x92#32).signExtend 64).toNat < 2^30
    rw [pc]
    decide
  refine CopyGuard.Caller.PlanCost.weaken (quietRead (C := C) avoid handler safe outside ip202664
    (StackCopy.tame_auto ip202664 rfl StackCopy.mxField_rfl)
    (by decide) (by decide) atV pc jump (fun _ => rfl) ?_) ?_
  · intro sample
    change StackCopy.awayEntries (v.pc + 5 + (0x92#32).signExtend 64) = true
    rw [pc]
    decide
  rintro t c ⟨sample,last⟩
  have changed : v.ram = Pipe.consumeRam p n x.ram := by rw [ram,hz.ram]
  refine ⟨⟨last.ready,last.seg,last.kept,last.data,last.caches,last.backing,_,?_,
    last.same,last.frame⟩,last.code⟩
  refine ⟨?_,?_,changed,?_,?_⟩
  · change v.pc + 5 + (0x92#32).signExtend 64 = 0x2026fb
    rw [pc]
    decide
  · change KeepsRegs [0] x.regs v.regs
    rw [regs]
    exact hz.regs
  · change Frame _ x.ram v.ram
    rw [changed]
    exact Pipe.consume_frame _ _ _
  intro q hq
  change (peek v.ram q).isSome
  rw [changed]
  exact memStore_isSome _ _ _ _ (memStore_isSome _ _ _ _ hq)

end Kernel.Proofs.Direct.ChildData.Measured
