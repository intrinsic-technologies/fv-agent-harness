import Kernel.Proofs.UserInstrOpcode

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

structure SafeFlags (before after : Addr) : Prop where
  masked : after.extractLsb' 9 1 = before.extractLsb' 9 1
  iopl : after.extractLsb' 12 2 = before.extractLsb' 12 2
  vm : after.extractLsb' 17 1 = before.extractLsb' 17 1

theorem SafeFlags.refl (f : Addr) : SafeFlags f f := ⟨rfl,rfl,rfl⟩

theorem SafeFlags.trans {f g h : Addr} (a : SafeFlags f g) (b : SafeFlags g h) :
    SafeFlags f h :=
  ⟨b.masked.trans a.masked,b.iopl.trans a.iopl,b.vm.trans a.vm⟩

theorem SafeFlags.bit (f : Addr) (lo : Nat) (x : BitVec 1)
    (pos : lo ≠ 9 ∧ lo ≠ 12 ∧ lo ≠ 13 ∧ lo ≠ 17) :
    SafeFlags f (Runtime.setSlice f lo 1 x) := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  all_goals
    rw [BitVec.getLsbD_extractLsb',BitVec.getLsbD_extractLsb',getLsbD_setSlice_one _ _ _ _ (by omega)]

theorem SafeFlags.status (f : Addr) (flags : StatusFlags) : SafeFlags f (flags.store f) := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  all_goals
    rw [BitVec.getLsbD_extractLsb',BitVec.getLsbD_extractLsb',flags.getLsbD_store]
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> decide

structure Regs where
  flags : Addr
  next : Addr
  rip : Addr
  branch : Bool
  regs : Runtime.Array 32 Addr

def Regs.linear (s : BusCpu) (ip f : Addr) : Regs := ⟨f,ip,s.RIP,s.Branch_Taken,s.GPR⟩

def Regs.apply (u : Regs) (s : BusCpu) : BusCpu :=
  { s with RFLAGS := u.flags, Next_IP := u.next, RIP := u.rip, Branch_Taken := u.branch,
           GPR := u.regs }

def Regs.finish (u : Regs) (s : BusCpu) (keep : Bool) (n : Nat) : BusCpu :=
  { u.apply (afterFetches s n) with
    Repeat_String_Operation := if keep then s.Repeat_String_Operation else false }

theorem Regs.completed (u : Regs) (s : BusCpu) (keep : Bool) (n : Nat) :
    finishDecoded keep (u.apply (afterFetches s n)) = u.finish s keep n := by
  cases keep <;> rfl

variable {i : Fin 16} {s z : BusCpu} {c : Instruction_Context} {ip : Addr} {x : BitVec 8}
  {n j : Nat} {keep esc : Bool}

theorem Regs.linear_resume (s : BusCpu) (ip f : Addr) (keep : Bool) (n : Nat)
    (next : Canonical ip) : ResumeOK s ((Regs.linear s ip f).finish s keep n) :=
  .straight rfl next

theorem FullReady.registers (h : FullReady s) (lma : s.IA32_EFER.LMA = 1)
    (u : Regs) (safe : SafeFlags s.RFLAGS u.flags) (keep : Bool) (n : Nat)
    (resume : ResumeOK s (u.finish s keep n)) :
    FullExit i s (.ok ()) (u.finish s keep n) := by
  have start := h.ready.post (i := i) n
  have post : Post i (ramCpu s) (u.finish s keep n) :=
    ⟨start.system,safe.masked,.inl h.ready.user,fun _ _ => rfl,start.reads,start.writes,h.ready.uart,by
      change ∀ x ∈ s.external.storesRev, _
      rw [h.ready.stores]
      intro x hx
      contradiction⟩
  have no : (u.finish s keep n).CPL ≠ 0 := by
    change s.CPL ≠ 0
    rw [h.ready.user]
    decide
  refine ⟨⟨.ok post (in64BitMode_of_flatCode64 h.ready.flat lma) (fun eq => (no eq).elim)
    (fun _ => ?_) ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ => id,id⟩,
    fun _ _ => ⟨h.ready.code.code,h.ready.code.data⟩⟩,fun _ =>
      ⟨rfl,h.ready.active,rfl,rfl,h.segments.transfer rfl rfl rfl rfl,fun _ =>
        ⟨h.fields.ss,h.fields.stack,h.fields.descriptor,h.fields.high,safe.iopl.trans h.fields.iopl,
          safe.vm.trans h.fields.vm,h.fields.sti,h.fields.concurrent⟩,fun eq => (no eq).elim,
        ⟨id,id,fun h => h.transfer rfl,fun _ => id,id,id,id,id,
      fun a => a.transfer rfl rfl rfl rfl,fun _ => id,id,id⟩⟩,fun _ _ => resume⟩
  have ok := h.ready.codeOK n
  exact ⟨rfl,ok.flat,ok.stack,ok.code,ok.data⟩

variable [inst : Bindings]

theorem Opcode.registers (op : Opcode i s esc c ip x n j keep) (h : FullReady s)
    (lma : s.IA32_EFER.LMA = 1) (u : Regs) (safe : SafeFlags s.RFLAGS u.flags) (k : Nat)
    (resume : ResumeOK s (u.finish s keep k))
    (run : ∀ z, Prefix.Variant i s z →
      (decoder esc ip c).run (afterFetches z n) = some (.ok (),u.apply (afterFetches z k))) :
    FullReplay i s := by
  have execute (z : BusCpu) (v : Prefix.Variant i s z) :
      Fetch_And_Execute.run z = some (.ok (),u.finish z keep k) := by
    rw [op.ok v (run z v),u.completed]
  refine ⟨.ok (),_,execute s (.self i s),h.registers lma u safe keep k resume,?_⟩
  intro st m es eq _
  have v : Prefix.Variant i s (perturb s st m es) := ⟨st,m,es,eq,rfl⟩
  exact ⟨_,execute _ v,⟨rfl,rfl,rfl,rfl,fun _ same => same⟩,
    (h.variant v).registers lma u safe keep k resume⟩

end Kernel.Proofs.Direct.UserInstr
