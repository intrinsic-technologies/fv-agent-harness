import Kernel.Proofs.UserInstrFarReturnsIretLift
import Kernel.Proofs.PrepTablesUserInstrChange

namespace Kernel.Proofs.Direct.UserInstr.Iret
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Statement
open scoped X86.Machine.Hardware
open GroupFive
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

def returned (t : BusCpu) : BusCpu :=
  unblock (Selector.Change.update .ss false (reloadCS t))

namespace returned
variable {s : BusCpu} {i : Fin 16} {e : MemEffect} {u : Regs} {keep : Bool}

theorem success (h : FullReady s) (cs : s.CS.selector = 0x2b)
    (lma : s.IA32_EFER.LMA = 1) (safe : SafeFlags s.RFLAGS u.flags)
    (confined : UserAccess.Confined i e.stores) (taken : u.branch = true)
    (target : Canonical u.rip) :
    FullExit i s (.ok ()) (returned (e.result u keep s)) := by
  have ctrl := e.controls u keep s
  have ne : s.CPL ≠ 0 := by rw [h.ready.user]; decide
  have p := unblock.post (Selector.Change.post .ss false
    (reloadCS.post (e.post u keep h safe confined)))
  have cont := unblock.continued (Selector.Change.continued .ss false
    (reloadCS.continued (e.continued u keep h safe) h.ready.user) h.ready.user) h.ready.user
  exact ⟨⟨.ok p (in64BitMode_of_flatCode64 RunNmi.ucs_flat lma) (fun bad => (ne bad).elim)
    (fun _ => ⟨cs.symm,RunNmi.ucs_flat,rfl,rfl,rfl⟩)
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,ctrl.backed,fun _ => rfl⟩,
    fun _ _ => ⟨rfl,rfl⟩⟩,
    fun _ => cont,
    fun _ _ => ResumeOK.taken taken target⟩

theorem replay (e : MemEffect) (u : Regs) (keep : Bool)
    (confined : UserAccess.Confined i e.stores)
    (s : BusCpu) (st : UInt8) (m : Ram) (es : List (String × String)) :
    ReplayWith es (returned (e.result u keep s))
      (returned (e.result u keep (perturb s st m es))) s.external.ram m := by
  have p := e.replay u keep confined s st m es
  exact ⟨p.trace,rfl,p.uart,p.stores,p.bytes⟩

theorem completed (e : MemEffect) (u : Regs) (keep : Bool) (s : BusCpu) :
    finishDecoded keep (returned (u.apply (e.apply s))) = returned (e.result u keep s) := by
  cases keep <;> rfl

end returned

variable [inst : Bindings] {s : BusCpu} {i : Fin 16} {keep : Bool} {c : Instruction_Context}
  {ip : Addr} {x : BitVec 8} {n j : Nat}

theorem Opcode.iretDone (op : Opcode i s false c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (u : Regs) (safe : SafeFlags s.RFLAGS u.flags) (e : MemEffect)
    (confined : UserAccess.Confined i e.stores) (taken : u.branch = true)
    (target : Canonical u.rip)
    (run : ∀ z, Prefix.Variant i s z → (decoder false ip c).run (afterFetches z n) =
      some (.ok (),returned (u.apply (e.apply z)))) :
    FullReplay i s := by
  have execute (z : BusCpu) (v : Prefix.Variant i s z) :
      Fetch_And_Execute.run z = some (.ok (),returned (e.result u keep z)) := by
    rw [op.ok v (run z v),returned.completed]
  refine ⟨.ok (),_,execute s (.self i s),
    returned.success d.ready extra.cs d.mode.lma safe confined taken target,?_⟩
  intro st m es eq _
  have v : Prefix.Variant i s (perturb s st m es) := ⟨st,m,es,eq,rfl⟩
  exact ⟨_,execute _ v,returned.replay e u keep confined s st m es,
    returned.success (d.ready.variant v) extra.cs d.mode.lma safe confined taken target⟩

end Kernel.Proofs.Direct.UserInstr.Iret
