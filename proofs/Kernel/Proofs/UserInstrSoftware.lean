import Kernel.Proofs.UserInstrLive
import Kernel.Proofs.UserFaultGate

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {s z : BusCpu} {i : Fin 16} {ip : Addr} {c : Instruction_Context}
  {x : BitVec 8} {keep : Bool} {n j : Nat}

def softwareInput (s : BusCpu) (k : Nat) (a : Addr) : BusCpu :=
  {afterFetches s k with Next_IP := a}

def softwareExit (s : BusCpu) (k : Nat) (a : Addr) (v : Int) : BusCpu :=
  UserFault.refused (UserFault.extZero (softwareInput s k a)) v

private abbrev Protection (i : Fin 16) (s : BusCpu) (v : Int) (t : BusCpu) :=
  PathExit i s (.error (.raised (.Exception_Info (UserFault.protection v)))) t

private theorem initial (h : FullReady s) (k : Nat) (a : Addr) (v : Int) :
    Protection i s v (UserFault.extZero (softwareInput s k a)) := by
  have post := h.ready.post (i := i) k
  have code := h.ready.codeOK k
  have hw : UserFault.Hardware (UserFault.protection v).vector := by
    change UserFault.Hardware GP_Exception
    unfold UserFault.Hardware
    decide
  have nodb : (UserFault.protection v).vector ≠ 1 := by
    change GP_Exception ≠ 1
    decide
  exact ⟨⟨.fault _ hw (fun bad => (nodb bad).elim) h.ready.active h.ready.stack h.ready.descriptor
    ⟨post.system,rfl,.inl h.ready.user,fun _ _ => rfl,post.reads,post.writes,h.ready.uart,post.stores⟩
    h.ready.user ⟨rfl,code.flat,code.stack,code.code,code.data⟩ h.ready.concurrent
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ => id,id⟩,fun _ _ => ⟨h.ready.code.code,h.ready.code.data⟩⟩,
    fun bad => by contradiction,fun _ =>
      ⟨rfl,h.ready.active,rfl,rfl,h.segments.transfer rfl rfl rfl rfl,
       ⟨id,id,fun f => f.transfer rfl,fun _ => id,id,id,id,id,
        fun data => data.transfer rfl rfl rfl rfl,fun _ => id,id,id⟩⟩⟩

variable {v : Int} {t : BusCpu}

private theorem probed (h : Protection i s v t) : Protection i s v (UserFault.probe t) := by
  obtain ⟨⟨out,roles⟩,_,ret⟩ := h
  cases out with
  | fault _ hw dbg active stack desc post user cs cc ctrl =>
    have old := ret trivial
    have code := roles trivial user
    have b := old.debug
    exact ⟨⟨.fault _ hw dbg active stack desc
      ⟨post.system,post.masked,.inl user,post.frame,post.reads,post.writes,post.uart,post.stores⟩
      user ⟨cs.selector,cs.flat,cs.stack,cs.code,cs.data⟩ cc
      ⟨ctrl.pat,ctrl.deft,ctrl.fixed,ctrl.base,ctrl.mask,ctrl.vmx,ctrl.backed,ctrl.nmi⟩,
      fun _ _ => ⟨code.code,code.data⟩⟩,fun bad => by contradiction,fun _ =>
      ⟨old.mxcsrMask,old.active,old.aet,old.event,old.segments.transfer rfl rfl rfl rfl,
        ⟨b.ssCode,b.ssData,fun f => (b.off f).transfer rfl,b.busLock,b.taskSwitch,b.breakpoint,
          b.msr,b.mxcsr,fun data => (b.data data).transfer rfl rfl rfl rfl,b.stack,b.flatStack,b.stackCode⟩⟩⟩

private theorem readGate (h : Protection i s v t) :
    Protection i s v (DescriptorRead.afterLinear t) := by
  obtain ⟨⟨out,roles⟩,_,ret⟩ := h
  cases out with
  | fault _ hw dbg active stack desc post user cs cc ctrl =>
    have old := ret trivial
    have code := roles trivial user
    have b := old.debug
    have reads := (UserFault.memory_ports "platform.io_read" PortReadEvent.mk (by decide)
      s.traceEventsRev.length t.traceEventsRev "load" 1).trans post.reads
    have writes := (UserFault.memory_ports "platform.io_write" PortWriteEvent.mk (by decide)
      s.traceEventsRev.length t.traceEventsRev "load" 1).trans post.writes
    exact ⟨⟨.fault _ hw dbg active stack desc
      ⟨post.system,post.masked,.inl user,post.frame,reads,writes,post.uart,post.stores⟩
      user ⟨cs.selector,cs.flat,cs.stack,cs.code,cs.data⟩ cc
      ⟨ctrl.pat,ctrl.deft,ctrl.fixed,ctrl.base,ctrl.mask,ctrl.vmx,ctrl.backed,ctrl.nmi⟩,
      fun _ _ => ⟨code.code,code.data⟩⟩,fun bad => by contradiction,fun _ =>
      ⟨old.mxcsrMask,old.active,old.aet,old.event,old.segments.transfer rfl rfl rfl rfl,
        ⟨b.ssCode,b.ssData,fun f => (b.off f).transfer rfl,b.busLock,b.taskSwitch,b.breakpoint,
          b.msr,b.mxcsr,fun data => (b.data data).transfer rfl rfl rfl rfl,b.stack,b.flatStack,b.stackCode⟩⟩⟩

theorem FullReady.software (h : FullReady s) (k : Nat) (a : Addr) (v : Int) :
    PathExit i s (.error (.raised (.Exception_Info (UserFault.protection v)))) (softwareExit s k a v) := by
  have step := probed (initial (i := i) h k a v)
  unfold softwareExit UserFault.refused
  split
  · exact readGate step
  · exact step

variable [inst : Bindings]

theorem Opcode.software (op : Opcode i s false c ip x n j keep) (d : DecoderState inst i s)
    (k : Nat) (a : Addr) (v : Int)
    (run : ∀ z, Prefix.Variant i s z → UserFault.Ready inst i z →
      (decoder false ip c).run (afterFetches z n) =
      some (.error (.raised (.Exception_Info (UserFault.protection v))),softwareExit z k a v)) :
    PathReplay i s := by
  have execute (z : BusCpu) (p : Prefix.Variant i s z) (h : UserFault.Ready inst i z) :=
    op.error p (run z p h)
  refine ⟨_,_,execute s (.self i s) d.delivery,d.ready.software k a v,?_⟩
  intro st m es eq back
  have p : Prefix.Variant i s (perturb s st m es) := ⟨st,m,es,eq,rfl⟩
  have pair : ReplayWith es (softwareInput s k a) (softwareInput (perturb s st m es) k a)
      s.external.ram m := ⟨rfl,rfl,rfl,rfl,fun _ same => same⟩
  exact ⟨_,execute _ p (d.delivery.perturb st m es eq back),UserFault.refused_replay v pair,
    (d.ready.variant p).software k a v⟩

end Kernel.Proofs.Direct.UserInstr
