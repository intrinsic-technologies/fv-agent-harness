import Kernel.Proofs.FxStateUserInstrFault
import Kernel.Proofs.FxStateUserInstrMxcsr
import Kernel.Proofs.UserInstrRegister

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option backward.isDefEq.lazyWhnfCore false

namespace Fx

def assign (s t : BusCpu) : BusCpu :=
  {s with
    oracle := t.oracle
    GPR := t.GPR
    RFLAGS := t.RFLAGS
    Next_IP := t.Next_IP
    ZMM := t.ZMM
    MXCSR := t.MXCSR
    FP87 := t.FP87
    FP87_FIP := t.FP87_FIP
    FP87_FCS := t.FP87_FCS
    FP87_FDP := t.FP87_FDP
    FP87_FDS := t.FP87_FDS
    FP87_FOP := t.FP87_FOP
    FP87_Control := t.FP87_Control
    FP87_Status := t.FP87_Status
    FP87_Tag_Word := t.FP87_Tag_Word}

def finish (s t : BusCpu) (keep : Bool) : BusCpu :=
  {assign s t with Repeat_String_Operation := if keep then s.Repeat_String_Operation else false}

theorem finish_eq (s t : BusCpu) (keep : Bool) :
    finishDecoded keep (assign s t) = finish s t keep := by
  cases keep <;> rfl

variable {i : Fin 16} {s z : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j : Nat} {keep esc : Bool} {x : BitVec 8}

theorem debug (s t : BusCpu) (keep : Bool) (mx : KeepsMX s t) :
    RetainDebug s (finish s t keep) :=
  ⟨id,id,fun h => h.transfer rfl,fun _ => id,id,id,id,mx,
    fun h => h.transfer rfl rfl rfl rfl,fun _ => id,id,id⟩

theorem exit (h : FullReady s) (mode : s.IA32_EFER.LMA = 1)
    (t : BusCpu) (safe : SafeFlags s.RFLAGS t.RFLAGS) (keep : Bool)
    (next : Canonical t.Next_IP) (mx : KeepsMX s t) :
    FullExit i s (.ok ()) (finish s t keep) := by
  have start := h.ready.post (i := i) 0
  have post : Post i (ramCpu s) (finish s t keep) :=
    ⟨start.system,safe.masked,.inl h.ready.user,fun _ _ => rfl,start.reads,start.writes,h.ready.uart,by
      change ∀ x ∈ s.external.storesRev, _
      rw [h.ready.stores]
      intro x hx
      contradiction⟩
  have no : (finish s t keep).CPL ≠ 0 := by
    change s.CPL ≠ 0
    rw [h.ready.user]
    decide
  have code := h.ready.codeOK 0
  refine ⟨⟨.ok post (in64BitMode_of_flatCode64 h.ready.flat mode) (fun eq => (no eq).elim)
    (fun _ => ⟨rfl,code.flat,code.stack,code.code,code.data⟩)
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ => id,id⟩,fun _ _ => ⟨h.ready.code.code,h.ready.code.data⟩⟩,
    fun _ => ⟨rfl,h.ready.active,rfl,rfl,h.segments.transfer rfl rfl rfl rfl,fun _ =>
      ⟨h.fields.ss,h.fields.stack,h.fields.descriptor,h.fields.high,safe.iopl.trans h.fields.iopl,
       safe.vm.trans h.fields.vm,h.fields.sti,h.fields.concurrent⟩,fun eq => (no eq).elim,
       debug s t keep mx⟩,
    fun _ _ => .straight rfl next⟩

variable [inst : Bindings]

theorem replay (op : Opcode i s esc c ip x n j keep) (h : FullReady s)
    (mode : Prefix.Mode s) (t : BusCpu) (safe : SafeFlags s.RFLAGS t.RFLAGS)
    (next : Canonical t.Next_IP) (mx : KeepsMX s t)
    (run : ∀ z, Prefix.Variant i s z →
      (decoder esc ip c).run (afterFetches z n) = some (.ok (),assign z t)) :
    PathReplay i s := by
  have execute (z : BusCpu) (v : Prefix.Variant i s z) :
      Fetch_And_Execute.run z = some (.ok (),finish z t keep) := by
    rw [op.ok v (run z v),finish_eq]
  refine ⟨_,_,execute s (.self i s),(exit h mode.lma t safe keep next mx).path,?_⟩
  intro st m es eq _
  have v : Prefix.Variant i s (perturb s st m es) := ⟨st,m,es,eq,rfl⟩
  exact ⟨_,execute _ v,⟨rfl,rfl,rfl,rfl,fun _ same => same⟩,
    (exit (h.variant v) mode.lma t safe keep next mx).path⟩

end Fx
end Kernel.Proofs.Direct.UserInstr
