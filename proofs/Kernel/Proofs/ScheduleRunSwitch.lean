import Kernel.Proofs.ScheduleRunCr3
import Kernel.Proofs.ScheduleRunModel

namespace Kernel.Proofs.Direct.Schedule
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Machine.Hardware SlotMem
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2400000

variable [inst : Bindings] {s : BusCpu}

structure Input [Bindings] (s : BusCpu) : Prop where
  armed : IRQ.Armed s
  code : CodeImage s.external.ram
  present : Present s.external.ram

theorem Input.core (h : Input s) : SlotCore inst s := h.armed.model

def Installed (m : Ram) : Option (Fin 16) → Prop
  | none => True
  | some i => SlotSupervisor.Branch m i

theorem SlotCore.switchRoot (h : SlotCore inst s) (i : Option (Fin 16))
    (ready : Installed s.external.ram i) :
    SlotCore inst (afterWriteCr3 s (root i)) := by
  have mach := h.machine
  refine ⟨⟨⟨mach.cr0,mach.pat,mach.deft,mach.fixed,mach.base,mach.mask⟩,mach.env,
    mach.cr4,mach.nxe,mach.lme,mach.lma,(root_bits i).1⟩,
    h.cs,h.code,h.mode,h.rpl,h.priv,h.debug,h.seg,⟨h.mapping.boot,?_⟩,h.stack⟩
  cases i with
  | none => exact .inl rfl
  | some j => exact .inr ⟨j,rfl,ready⟩

theorem Input.switchRoot (h : Input s) (i : Option (Fin 16))
    (ready : Installed s.external.ram i) : Input (afterWriteCr3 s (root i)) := by
  have hc := h.core.switchRoot i ready
  have q := h.armed.ready
  have a := h.armed.cpu
  have f := hc.machine.env.features (afterWriteCr3 s (root i))
  refine ⟨⟨⟨a.cs,a.efer,a.cr4,a.debug,a.aet⟩,
    ⟨?_,q.active,q.sti,q.movss,q.singleStep,q.taskSwitch,q.breakpoint,q.busLock,
      q.tf,q.rf,rfl,q.msr⟩,⟨f _,f _,f _,f _,f _,f _⟩,hc⟩,h.code,h.present⟩
  exact q.event

theorem switch_step (h : Input s) (pc : s.RIP = 0x2074ec)
    (vmx : s.VMX_Operation_Mode = .Outside_VMX_Operation)
    (i : Option (Fin 16)) (src : s.GPR[7] = root i) (ready : Installed s.external.ram i) :
    let t := afterWriteCr3 s (root i)
    X86.Machine.step s = some (.next t) ∧ Input t ∧ t.RIP = 0x2074ef ∧
      c6iMetalLayout.activeSlotOfCR3 t.CR3 = i ∧ t.external = s.external ∧
      t.traceEventsRev = s.traceEventsRev := by
  have enc : Encoded s.RIP [0x0f,0x22,0xdf] := pc.symm ▸ encoded_cr3
  have step := mov_cr3 s h.armed h.core.machine h.core.priv vmx
    (by rw [src]; exact (root_bits i).1) (enc.fetch h.code) enc.low
  rw [src,(root_bits i).2] at step
  refine ⟨step,h.switchRoot i ready,?_,active_root i,rfl,rfl⟩
  simp [afterWriteCr3,finishStep,finishDecoded,transferInput,withNextIP,afterFetches,
    beforeFetch,resetStepFields,h.armed.ready.msr,pc]

def returned (s : BusCpu) : BusCpu :=
  afterStep s 1 fun v => retState (withNextIP v (BitVec.add s.RIP 1#64))

theorem return_step (h : Input s) (enc : Encoded s.RIP [0xc3])
    (sp : Inside Inputs (stackPtr s) 8) {ret : Addr}
    (word : memLoad s.external.ram (stackPtr s) 64 = ret) (low : ret.toNat < 2^30) :
    X86.Machine.step s = some (.next (returned s)) ∧
      Realizes s (returned s) ⟨ret,Vector.set s.GPR (gprIndex 4) (stackPtr s + 8),
        s.RFLAGS,.none⟩ := by
  have rd : stackTop s = ret :=
    (BusMemory.load_ram s.external (stackPtr s) 64 sp.1).trans word
  have guard : DataReadable s (stackPtr s) 8 :=
    ⟨sp.1,sp.2.1,fun j hj => h.present _ (sp.byte j hj)⟩
  have step := IRQ.Library.X86Proofs.ret_step s h.armed (enc.fetch h.code) enc.low guard
    (by rw [rd]; exact low)
  exact ⟨step,rfl,rd,merge64 _ _ _,rfl,rfl,.memory "load"⟩

omit inst in
theorem encoded_return : Encoded 0x2074ef [0xc3] := by decide +kernel

end Kernel.Proofs.Direct.Schedule
