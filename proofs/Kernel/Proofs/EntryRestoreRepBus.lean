import Kernel.Proofs.EntryRestoreRepStep
import Kernel.Proofs.BusMemoryHighLogical
import Kernel.Proofs.LiveCertificateReady

namespace Kernel.Proofs.Direct.EntryRestore.Rep
open X86 X86.Machine X86.Helpers X86Proofs
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.PageTable
open Kernel.Spec.Execution Kernel.Spec.Guarantees
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def normalized (a : PlatformState) : PlatformState :=
  {a with cpu := clearRep (clearResumeFlag a.cpu)}

theorem normalized_eq {a : PlatformState} (rep : a.cpu.Repeat_String_Operation = false)
    (rf : Prelude.RFLAGS.ResumeFlagClear a.cpu.RFLAGS) : normalized a = a := by
  have clr : clearResumeFlag a.cpu = a.cpu :=
    congrArg Prod.snd (setRF_zero_run a.cpu rf)
  unfold normalized
  rw [clr,clearRep_eq rep]

theorem normalize_raise (a : PlatformState) (x : Option AsyncSignal) :
    normalized (raiseSignal x a) = raiseSignal x (normalized a) := by
  rcases x with _ | (_ | v) <;> rfl

variable {s : BusCpu} {a : PlatformState} {w : InitialWorld} {e : PlatformEnv}
  {p : Addr} {k : Op}

theorem core_repeat {inst : Bindings} (h : Core inst (clearRep s)) : Core inst s := by
  have m := h.machine
  exact ⟨⟨⟨m.cr0,m.pat,m.deft,m.fixed,m.base,m.mask⟩,m.env,m.cr4,m.nxe,m.lme,m.lma,m.cr3⟩,
    h.cs,h.code,h.mode,h.rpl,h.priv,h.debug,h.seg,h.mapping,h.stack⟩

theorem low_write {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] (s : X86.State σ)
    (core : MemoryModel.ModelReady (clearResumeFlag s))
    (es : s.ES.is_code.isSome ∧ s.ES.is_64bit_mode_data_segment.isSome)
    (base : regRdi s = p) (low : p.toNat + k.width ≤ memoryLimit σ)
    (mem : DataModel.Accessible .Memory_Write s.external p k.width) :
    MappedWrite p k.bits (stage k s) := by
  have data : DataModel.DataReady (stage k s) :=
    DataModel.dataReady_of_fixedPart (DataModel.modelReady_dataReady core) rfl rfl
  have addr : rdi.read (stage k s) = p := by rw [Operand.read_reg64]; exact base
  have seg := SegAccess.nullData (stage k s).ES es.1 es.2 (rdi.read (stage k s))
  rw [addr] at seg
  unfold MappedWrite
  rw [addr]
  exact logicalMemWrite_run_seg _ data _ _ p seg k.bits (by cases k <;> decide) _ low mem

theorem high_write [inst : Bindings] (core : Core inst (clearResumeFlag s))
    (es : s.ES.is_code.isSome ∧ s.ES.is_64bit_mode_data_segment.isSome)
    (root : s.CR3 = 0x1a00000) (pt : BootPT.Ready s.external.ram)
    (hi : BusMemory.High (regRdi s) p k.width)
    (mem : ∀ i, i < k.width → (peek s.external.ram (p + BitVec.ofNat 64 i)).isSome) :
    MappedWrite p k.bits (stage k s) := by
  have data : Core inst (stage k s) := core.transfer_eq rfl rfl
  have seg := SegAccess.nullData (stage k s).ES es.1 es.2 (rdi.read (stage k s))
  have addr : rdi.read (stage k s) = regRdi s := by rw [Operand.read_reg64]; rfl
  rw [← addr] at hi
  exact BusMemory.High.logical_write (n := k.bits) hi data root pt seg
    (by cases k <;> decide) _ mem _ (AlignmentOk.normal _ _)

structure Target (k : Op) (p : Addr) (s : BusCpu) : Prop where
  mapped : (regRdi s = p ∧ 0x100000 ≤ p.toNat ∧ p.toNat + k.width ≤ 2^30) ∨
    (BusMemory.High (regRdi s) p k.width ∧ s.CR3 = 0x1a00000 ∧ BootPT.Ready s.external.ram)
  backed : ∀ i, i < k.width → (peek s.external.ram (p + BitVec.ofNat 64 i)).isSome

theorem Target.other (h : Target k p s) (u : Uart.Bus)
    (support : Frame Support s.external.ram u.ram)
    (dest : ∀ i, i < k.width → peek u.ram (p + BitVec.ofNat 64 i) =
      peek s.external.ram (p + BitVec.ofNat 64 i)) :
    Target k p {s with external := u} := by
  refine ⟨?_,fun i hi => ?_⟩
  · rcases h.mapped with low | ⟨hi,root,pt⟩
    · exact .inl low
    · exact .inr ⟨hi,root,pt.frame (support.mono fun _ hp => .inr (.inl hp))⟩
  · change (peek u.ram _).isSome
    rw [dest i hi]
    exact h.backed i hi

theorem raw [inst : Bindings] (stride : Prelude.UnitStringStride inst)
    (cpu : CpuInput (clearRep (clearResumeFlag s)))
    (es : s.ES.is_code.isSome ∧ s.ES.is_64bit_mode_data_segment.isSome)
    (df : DirectionFlagClear s.RFLAGS)
    (ip : s.RIP.toNat ∈ k.pcs) (nz : regRcx s ≠ 0) (dst : Target k p s) :
    X86.Machine.step s = some (.next (result k p s)) := by
  have armed := cpu.armed
  have c := armed.cpu
  have q := armed.ready
  have core : Core inst (clearResumeFlag s) := core_repeat armed.model
  have run : IRQ.ArmedCore (clearResumeFlag s) :=
    ⟨c.cs,c.efer.lma,c.cr4,c.debug,c.aet,q.event,q.active,q.sti,q.movss,q.singleStep,
      q.taskSwitch,q.breakpoint,q.busLock,q.tf,q.rf⟩
  have f := core.machine.env.features (clearResumeFlag s)
  have enc := pinned k s.RIP ip
  have direction : DirectionFlagClear (clearResumeFlag s).RFLAGS :=
    (extract_clear s.RFLAGS 10 (by decide) (by decide)).trans df
  refine step k p s stride run q.msr core ⟨f _,f _,f _,f _,f _,f _⟩
    (enc.fetch cpu.code) enc.low direction nz ?_
  rcases dst.mapped with ⟨base,lo,lim⟩ | ⟨hi,root,pt⟩
  · exact low_write s core es base lim ⟨lo,dst.backed⟩
  · exact high_write core es root pt hi dst.backed

variable [Kernel.Proofs.NetworkConfig]

theorem bus (ready : Live.Ready w e (normalized a)) (clear : ¬ Resume.Pending a)
    (es : a.cpu.ES.is_code.isSome ∧ a.cpu.ES.is_64bit_mode_data_segment.isSome)
    (df : DirectionFlagClear a.cpu.RFLAGS)
    (ip : a.cpu.RIP.toNat ∈ k.pcs) (nz : regRcx a.cpu ≠ 0) (dst : Target k p (input e a)) :
    BusStep e a (result k p (input e a)) := by
  letI : Bindings := bindAt e a
  exact raw (s := input e a) (fun _ _ _ _ => rfl) (ready.cpu.cpuInput clear) es df ip nz dst

end Kernel.Proofs.Direct.EntryRestore.Rep
