import Kernel.Proofs.EntryRestoreRepPrepResume
import Kernel.Proofs.EntryRestoreRepBus
import Kernel.Proofs.PrepRamEncoded
import Kernel.Proofs.PrepJoinRestore

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.EntryRestore.Rep.Prep
open X86 X86.Machine X86.Helpers X86Proofs
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.GrubBoot
open Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Statement
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.PrepRam

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {j : BootFill} {i : Nat} {s : GrubBoot.State} {e : PlatformEnv}
  {hw : GrubBoot.Hardware}

omit [Kernel.Proofs.NetworkConfig] in
theorem BootFill.offGate (j : BootFill) (p : Addr) (hp : j.area p) :
    ¬ PrepNmi.Area j.early p := by
  cases j <;> simp only [area,Window,base,count,op,Op.width,Op.bits,PrepNmi.Area,
    early,Bool.false_eq_true,↓reduceIte] at * <;> omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Cursor.frameArea (h : Cursor j i s) (a : Option AsyncSignal) :
    Frame (fun p => ¬ j.area p) s.cpu.external (post j i a s).cpu.external := by
  rw [h.memory]
  intro p hp
  exact memStore_getElem?_of_ne _ _ _ p fun u hu eq => hp (eq ▸ h.offset u hu)

omit [Kernel.Proofs.NetworkConfig] in
theorem normalRaise (a : Option AsyncSignal) (t : X86.State Ram) :
    PrepNmi.Normal (raiseCpuSignal a t) = raiseCpuSignal a (PrepNmi.Normal t) := by
  rcases a with _ | (_ | _) <;> rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem postClear (j : BootFill) (i : Nat) (a : Option AsyncSignal) (s : GrubBoot.State) :
    clearResumeFlag (post j i a s).cpu = (post j i a s).cpu := by
  have clear : Prelude.RFLAGS.ResumeFlagClear (post j i a s).cpu.RFLAGS := by
    rw [flags]
    exact ⟨PrepNmi.clean_zero s.cpu.RFLAGS⟩
  exact congrArg Prod.snd (setRF_zero_run _ clear)

omit [Kernel.Proofs.NetworkConfig] in
theorem normalFixed (j : BootFill) (i : Nat) (a : Option AsyncSignal) (s : GrubBoot.State) :
    fixedPart (PrepNmi.Normal (post j i a s).cpu) =
      fixedPart (raiseCpuSignal a (PrepNmi.Normal s.cpu)) := by
  rw [← normalRaise]
  change fixedPart (clearRep (clearResumeFlag _)) = _
  rw [postClear]
  exact fixed j i a s

omit [Kernel.Proofs.NetworkConfig] in
theorem Cursor.done (h : Cursor j i s) (a : Option AsyncSignal) (last : i+1 = j.count) :
    PrepNmi.Normal (post j i a s).cpu = (post j i a s).cpu := by
  unfold PrepNmi.Normal
  rw [postClear]
  apply clearRep_eq
  rw [h.repeating,last]
  simp

omit [Kernel.Proofs.NetworkConfig] in
theorem Cursor.context (h : Cursor j i s) (a : Option AsyncSignal)
    (ctx : PrepNmi.Context j.early (PrepNmi.Normal s.cpu)) :
    PrepNmi.Context j.early (PrepNmi.Normal (post j i a s).cpu) := by
  have eq : (raiseCpuSignal a (PrepNmi.Normal s.cpu)).external = s.cpu.external := by
    rcases a with _ | (_ | _) <;> rfl
  refine (ctx.raise a).transfer (normalFixed j i a s) ?_ ?_ ?_
  · rw [eq]
    exact (h.frameArea a).mono fun p hp hit => j.offGate p hit hp
  · rw [eq]
    exact (h.frameArea a).mono fun p hp hit => j.offScratch p hit hp
  · intro early
    change regRsp (post j i a s).cpu = _
    simp only [regRsp,h.regs a,Vector.getElem_set]
    exact ctx.rsp early

theorem Cursor.moveArmed (h : Cursor j i s) (a : Option AsyncSignal)
    (code : Immutable s.cpu.external)
    (armed : letI := GrubBoot.bindings e hw s.pci s.index
             IRQ.Armed (PrepNmi.Normal (raiseCpuSignal a s.cpu))) :
    PrepPlan.Move e hw a s (post j i a s) := by
  letI inst := GrubBoot.bindings e hw s.pci s.index
  let t := raiseCpuSignal a s.cpu
  have c := armed.cpu
  have q := armed.ready
  have model : PrepRam.Core inst (PrepNmi.Normal t) := armed.model
  have core : PrepRam.Core inst (clearResumeFlag t) :=
    model.flagsRepeat (clearResumeFlag t).RFLAGS t.Repeat_String_Operation
  have run : IRQ.ArmedCore (clearResumeFlag t) :=
    ⟨c.cs,c.efer.lma,c.cr4,c.debug,c.aet,q.event,q.active,q.sti,q.movss,q.singleStep,
      q.taskSwitch,q.breakpoint,q.busLock,q.tf,q.rf⟩
  have ip : t.RIP = j.pc := by rcases a with _ | (_ | _) <;> exact h.ip
  have dst : regRdi t = j.ptr i := by rcases a with _ | (_ | _) <;> exact h.dst
  have nz : regRcx t ≠ 0 := by rcases a with _ | (_ | _) <;> exact h.nz
  have df : DirectionFlagClear t.RFLAGS := by rcases a with _ | (_ | _) <;> exact h.df
  have es : t.ES.is_code.isSome ∧ t.ES.is_64bit_mode_data_segment.isSome := by
    rcases a with _ | (_ | _) <;> exact h.es
  have ext : t.external = s.cpu.external := by rcases a with _ | (_ | _) <;> rfl
  have enc : Encoded t.RIP j.op.bytes := ip.symm ▸ j.encoded
  have f := core.machine.env.features (clearResumeFlag t)
  have log : NoPort s.cpu.traceEventsRev (post j i a s).cpu.traceEventsRev := by
    change NoPort _ (("isa.memory","store") :: (raiseCpuSignal a s.cpu).traceEventsRev)
    rw [PrepPlan.raised_trace]
    exact NoPort.memory _
  refine PrepPlan.Move.noPort (active h) ?_ log.empty.1 log.empty.2
  refine Rep.step j.op (j.ptr i) t (fun _ _ _ _ => rfl) run q.msr core
    ⟨f _,f _,f _,f _,f _,f _⟩ ?_ enc.low
    ((extract_clear t.RFLAGS 10 (by decide) (by decide)).trans df) nz ?_
  · have im : Immutable t.external := by rw [ext]; exact code
    exact PrepRam.encodedAt (s := clearResumeFlag t) im enc
  · have bound := h.inside
    have atPtr : (j.ptr i).toNat = j.loc i := addr_nat (by omega)
    refine low_write t core es dst ?_ ?_
    · change (j.ptr i).toNat + j.op.width ≤ 2^30
      omega
    · rw [ext]
      exact ⟨⟨by omega,.inr (by omega)⟩,fun u hu => h.mem _ (h.offset u hu)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem postRecord (j : BootFill) (i : Nat) (a : Option AsyncSignal) (s : GrubBoot.State) :
    residue (PrepNmi.Normal (post j i a s).cpu) =
      Direct.record j.op.bytes.length .store (fun _ => false)
        {raiseCpuSignal a (PrepNmi.Normal s.cpu) with external := ()} := by
  rw [← normalRaise]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem postStable (j : BootFill) (i : Nat) (a : Option AsyncSignal) (s : GrubBoot.State)
    {z : X86.State Unit} (h : PrepJoin.stablePart (PrepNmi.Normal s.cpu) = z)
    (canonical : beforeFetch z = z) :
    PrepJoin.stablePart (PrepNmi.Normal (post j i a s).cpu) = z :=
  PrepJoin.record_state (PrepJoin.raised_state h a) (postRecord j i a s) canonical

omit [Kernel.Proofs.NetworkConfig] in
theorem postVector (j : BootFill) (i : Nat) (a : Option AsyncSignal) (s : GrubBoot.State)
    (h : PrepJoin.VectorBound s.cpu) : PrepJoin.VectorBound (post j i a s).cpu :=
  PrepJoin.record_vector (x := raiseCpuSignal a (PrepNmi.Normal s.cpu))
    (y := PrepNmi.Normal (post j i a s).cpu)
    (PrepJoin.VectorBound.raise (cpu := PrepNmi.Normal s.cpu) h a) (postRecord j i a s)

end Kernel.Proofs.Direct.EntryRestore.Rep.Prep
