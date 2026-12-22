import Kernel.Proofs.PrepTablesUserInstrWrite
import Kernel.Proofs.UserInstrMemory

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

namespace Selector.Change

def update (x : Selector.Change) (shadow : Bool) (s : BusCpu) : BusCpu :=
  if shadow then x.apply s else {x.apply s with Event_Blocked := s.Event_Blocked}

variable {s t : BusCpu} {i : Fin 16} {e : MemEffect} {u : Regs} {keep : Bool}

theorem post (x : Selector.Change) (shadow : Bool) (p : Post i (ramCpu s) t) :
    Post i (ramCpu s) (x.update shadow t) := by
  cases shadow <;> cases x <;>
    exact ⟨p.system,p.masked,p.control,p.frame,p.reads,p.writes,p.uart,p.stores⟩

theorem debug (x : Selector.Change) (shadow : Bool) (s : BusCpu) :
    RetainDebug s (x.update shadow s) := by
  have data := x.ordinary (s := s)
  have ss := x.stack (s := s)
  cases shadow <;> cases x <;>
    exact ⟨id,id,fun h => h.transfer rfl,fun _ => id,id,id,id,id,
      fun h => (data h).transfer rfl rfl rfl rfl,fun _ => ss,id,id⟩

theorem continued (x : Selector.Change) (shadow : Bool)
    (a : Continued s t) (user : t.CPL = 3) :
    Continued s (x.update shadow t) := by
  have seg := x.segments a.segments
  have uf := x.fields (a.user user)
  have dbg := x.debug shadow t
  have ne : t.CPL ≠ 0 := by rw [user]; decide
  cases shadow <;> cases x <;>
    exact ⟨a.mxcsrMask,a.active,a.aet,a.event,seg.transfer rfl rfl rfl rfl,
      fun _ => ⟨uf.ss,uf.stack,uf.descriptor,uf.high,uf.iopl,uf.vm,uf.sti,uf.concurrent⟩,
      fun bad => (ne bad).elim,a.debug.trans dbg id⟩

theorem success (x : Selector.Change) (shadow : Bool) (h : FullReady s)
    (lma : s.IA32_EFER.LMA = 1) (safe : SafeFlags s.RFLAGS u.flags)
    (confined : UserAccess.Confined i e.stores) (resume : ResumeOK s (e.result u keep s)) :
    FullExit i s (.ok ()) (x.update shadow (e.result u keep s)) := by
  have p := x.post shadow (e.post u keep h safe confined)
  have ctrl := e.controls u keep s
  have cont := x.continued shadow (e.continued u keep h safe) h.ready.user
  have code := h.ready.codeOK 0
  have ne : s.CPL ≠ 0 := by rw [h.ready.user]; decide
  cases shadow <;> cases x <;>
    exact ⟨⟨.ok p (in64BitMode_of_flatCode64 h.ready.flat lma) (fun bad => (ne bad).elim)
      (fun _ => ⟨rfl,code.flat,code.stack,code.code,code.data⟩)
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,ctrl.backed,id⟩,
      fun _ _ => ⟨h.ready.code.code,h.ready.code.data⟩⟩,fun _ => cont,fun _ _ => resume⟩

theorem replay (x : Selector.Change) (shadow : Bool) (e : MemEffect) (u : Regs) (keep : Bool)
    (confined : UserAccess.Confined i e.stores)
    (s : BusCpu) (st : UInt8) (m : Ram) (es : List (String × String)) :
    ReplayWith es (x.update shadow (e.result u keep s))
      (x.update shadow (e.result u keep (perturb s st m es))) s.external.ram m := by
  have p := e.replay u keep confined s st m es
  cases shadow <;> cases x <;> exact ⟨p.trace,rfl,p.uart,p.stores,p.bytes⟩

theorem completed (x : Selector.Change) (shadow : Bool) (e : MemEffect) (u : Regs)
    (keep : Bool) (s : BusCpu) :
    finishDecoded keep (x.update shadow (u.apply (e.apply s))) =
      x.update shadow (e.result u keep s) := by
  cases shadow <;> cases x <;> cases keep <;> rfl

end Selector.Change

variable [inst : Bindings] {s : BusCpu} {i : Fin 16} {esc keep : Bool} {c : Instruction_Context}
  {ip : Addr} {x : BitVec 8} {n j : Nat}

theorem Opcode.segment (op : Opcode i s esc c ip x n j keep) (d : DecoderState inst i s)
    (u : Regs) (safe : SafeFlags s.RFLAGS u.flags) (e : MemEffect)
    (confined : UserAccess.Confined i e.stores) (resume : ResumeOK s (e.result u keep s))
    (change : Selector.Change) (shadow : Bool)
    (run : ∀ z, Prefix.Variant i s z → (decoder esc ip c).run (afterFetches z n) =
      some (.ok (),change.update shadow (u.apply (e.apply z)))) :
    FullReplay i s := by
  have execute (z : BusCpu) (v : Prefix.Variant i s z) :
      Fetch_And_Execute.run z = some (.ok (),change.update shadow (e.result u keep z)) := by
    rw [op.ok v (run z v),change.completed]
  refine ⟨.ok (),_,execute s (.self i s),
    change.success shadow d.ready d.mode.lma safe confined resume,?_⟩
  intro st m es eq _
  have v : Prefix.Variant i s (perturb s st m es) := ⟨st,m,es,eq,rfl⟩
  exact ⟨_,execute _ v,change.replay shadow e u keep confined s st m es,
    change.success shadow (d.ready.variant v) d.mode.lma safe confined resume⟩

end Kernel.Proofs.Direct.UserInstr
