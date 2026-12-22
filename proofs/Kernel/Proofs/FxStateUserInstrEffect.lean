import Kernel.Proofs.FxStateUserInstrPure
import Kernel.Proofs.UserInstrEffects

namespace Kernel.Proofs.Direct.UserInstr.Fx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 280000
set_option backward.isDefEq.lazyWhnfCore false

def effect (e : MemEffect) (s t : BusCpu) (keep clear : Bool) : BusCpu :=
  {finish (e.apply s) t keep with
    Debug_Single_Step_Trap_Detected := if clear then false else s.Debug_Single_Step_Trap_Detected
    Debug_Task_Switch_Trap_Detected := if clear then false else s.Debug_Task_Switch_Trap_Detected
    Debug_Breakpoint_Trap_Detected := if clear then false else s.Debug_Breakpoint_Trap_Detected
    Debug_Bus_Lock_Trap_Detected := if clear then false else s.Debug_Bus_Lock_Trap_Detected
    Debug_Breakpoints_Matched := if clear then 0 else s.Debug_Breakpoints_Matched}

variable {i : Fin 16} {s t : BusCpu} {err : Prefix.Error}

theorem effect_debug (e : MemEffect) (keep clear : Bool) (mx : KeepsMX s t) :
    RetainDebug s (effect e s t keep clear) := by
  refine ⟨id,id,fun f => f.transfer rfl,?_,?_,?_,id,mx,
    fun f => f.transfer rfl rfl rfl rfl,fun _ => id,id,id⟩
  · intro _ h
    cases clear
    · exact h
    · rfl
  · intro h
    cases clear
    · exact h
    · rfl
  · intro h
    cases clear
    · exact h
    · rfl

theorem effect_post (e : MemEffect) (keep clear : Bool) (h : FullReady s)
    (safe : SafeFlags s.RFLAGS t.RFLAGS) (confined : UserAccess.Confined i e.stores) :
    Post i (ramCpu s) (effect e s t keep clear) := by
  have p := e.post (.linear s t.Next_IP t.RFLAGS) keep h safe confined
  exact ⟨p.system,p.masked,.inl h.ready.user,p.frame,p.reads,p.writes,p.uart,p.stores⟩

theorem effect_controls (e : MemEffect) (s t : BusCpu) (keep clear : Bool) :
    Controls s (effect e s t keep clear) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,(e.controls (.linear s t.Next_IP t.RFLAGS) keep s).backed,id⟩

theorem effect_pair (e : MemEffect) (keep clear : Bool) (confined : UserAccess.Confined i e.stores)
    (s t : BusCpu) (st : UInt8) (m : Ram) (es : List (String × String)) :
    ReplayWith es (effect e s t keep clear) (effect e (perturb s st m es) t keep clear)
      s.external.ram m := by
  have p := e.replay (.linear s t.Next_IP t.RFLAGS) keep confined s st m es
  exact ⟨p.trace,rfl,p.uart,p.stores,p.bytes⟩

theorem vector_ok {v : Int} (mem : v ∈ ([6,7,12,13,14,16,17,19] : List Int)) :
    UserFault.Hardware v ∧ v ≠ 1 := by
  have valid : ∀ x ∈ ([6,7,12,13,14,16,17,19] : List Int), UserFault.Hardware x ∧ x ≠ 1 := by
    unfold UserFault.Hardware
    decide
  exact valid v mem

theorem fault_exit (e : MemEffect) (clear : Bool) (h : FullReady s)
    (safe : SafeFlags s.RFLAGS t.RFLAGS) (mx : KeepsMX s t)
    (confined : UserAccess.Confined i e.stores) (cause : Stops err) :
    PathExit i s (.error err) (effect e s t true clear) := by
  have code := h.ready.codeOK 0
  refine ⟨⟨?_,fun _ _ => ⟨h.ready.code.code,h.ready.code.data⟩⟩,fun eq => by contradiction,
    fun _ => ⟨rfl,h.ready.active,rfl,rfl,h.segments.transfer rfl rfl rfl rfl,
      effect_debug e true clear mx⟩⟩
  cases cause with
  | gap _ tag => exact .gap tag
  | trap info vec =>
    obtain ⟨hw,ne⟩ := vector_ok vec
    exact .fault info hw (fun eq => (ne eq).elim) h.ready.active h.ready.stack
      h.ready.descriptor (effect_post e true clear h safe confined) h.ready.user
      ⟨rfl,code.flat,code.stack,code.code,code.data⟩ h.ready.concurrent
      (effect_controls e s t true clear)

variable [inst : Bindings] {ip : Addr} {c : Instruction_Context} {esc keep : Bool}
  {n j : Nat} {x : BitVec 8}

theorem fault_replay (op : Opcode i s esc c ip x n j keep) (h : FullReady s)
    (t : BusCpu) (e : MemEffect) (clear : Bool)
    (safe : SafeFlags s.RFLAGS t.RFLAGS) (mx : KeepsMX s t)
    (confined : UserAccess.Confined i e.stores) (cause : Stops err)
    (run : ∀ z, Prefix.Variant i s z → (decoder esc ip c).run (afterFetches z n) =
      some (.error err,effect e z t true clear)) : PathReplay i s := by
  refine ⟨_,_,op.error (.self i s) (run s (.self i s)),fault_exit e clear h safe mx confined cause,?_⟩
  intro st m es agree _
  have v : Prefix.Variant i s (perturb s st m es) := ⟨st,m,es,agree,rfl⟩
  exact ⟨_,op.error v (run _ v),effect_pair e true clear confined s t st m es,
    fault_exit e clear (h.variant v) safe mx confined cause⟩

end Kernel.Proofs.Direct.UserInstr.Fx
