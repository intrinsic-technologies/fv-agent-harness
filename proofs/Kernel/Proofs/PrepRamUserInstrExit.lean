import Kernel.Proofs.PrepRamUserInstrFrame
import Kernel.Proofs.UserInstrLive

namespace Kernel.Proofs.Direct.UserInstr.Strings
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 370000

variable {i : Fin 16} {s z : BusCpu} {r : Result Unit} {u : Change} {next : Addr}

theorem Sound.full (h : Sound i s r u) (ready : FullReady s) (lma : s.IA32_EFER.LMA = 1)
    (can : Canonical next) : FullExit i s r (u.atNext s next) := by
  have no : (u.atNext s next).CPL ≠ 0 := by
    change s.CPL ≠ 0
    rw [ready.ready.user]
    decide
  exact ⟨h.exit ready.ready lma next,fun _ =>
    ⟨rfl,ready.ready.active,rfl,rfl,ready.segments.transfer rfl rfl rfl rfl,fun _ =>
      ⟨ready.fields.ss,ready.fields.stack,ready.fields.descriptor,ready.fields.high,
       h.flags.iopl.trans ready.fields.iopl,h.flags.vm.trans ready.fields.vm,
       ready.fields.sti,ready.fields.concurrent⟩,fun eq => (no eq).elim,
     ⟨id,id,fun b => b.transfer rfl,fun _ => id,id,id,id,id,
      fun a => a.transfer rfl rfl rfl rfl,fun _ => id,id,id⟩⟩,fun _ _ => .straight rfl can⟩

def Change.finish (u : Change) (r : Result Unit) (keep : Bool) : Change :=
  match r with
  | .ok _ => {u with again := if keep then u.again else false}
  | .error _ => u

theorem Sound.finish (h : Sound i s r u) (keep : Bool) : Sound i s r (u.finish r keep) := by
  cases r <;> exact ⟨h.allowed,h.flags,h.stores⟩

def beginAt (s : BusCpu) (k : Nat) (next : Addr) : BusCpu :=
  {afterFetches s k with Next_IP := next}

theorem beginVariant (v : Prefix.Variant i s z) (k : Nat) (next : Addr) :
    Prefix.Variant i (beginAt s k next) (beginAt z k next) := by
  obtain ⟨st,m,es,eq,rfl⟩ := v
  exact ⟨st,m,es,eq,rfl⟩

variable [inst : Bindings] {c : Instruction_Context} {ip : Addr} {x : BitVec 8}
  {n j k : Nat} {keep : Bool}

theorem execute (op : Opcode i s false c ip x n j keep) (v : Prefix.Variant i s z)
    (run : (decoder false ip c).run (afterFetches z n) = some (r,u.atNext z next)) :
    Fetch_And_Execute.run z = some (r,(u.finish r keep).atNext z next) := by
  cases r with
  | error _ => exact op.error v run
  | ok _ =>
    rw [op.ok v run]
    cases keep <;> rfl

theorem liftIteration (op : Opcode i s false c ip x n j keep) (d : DecoderState inst i s)
    (can : Canonical next) {act : Walk.Action Unit} (it : Iteration i (beginAt s k next) act)
    (run : ∀ z, Prefix.Variant i s z →
      (decoder false ip c).run (afterFetches z n) = some (act.run (beginAt z k next))) :
    PathReplay i s := by
  obtain ⟨res,e,ok,step⟩ := it
  have h : Sound i s res e := ⟨ok.allowed,ok.flags,ok.stores⟩
  have finished := h.finish keep
  have done (z : BusCpu) (vz : Prefix.Variant i s z) :
      Fetch_And_Execute.run z = some (res,(e.finish res keep).atNext z next) := by
    apply execute op vz
    rw [run z vz,step _ (beginVariant vz k next)]
    rfl
  have lma := d.hardware.machine.lma
  refine FullReplay.path ⟨res,_,done s (.self i s),finished.full d.ready lma can,?_⟩
  intro st m es eq _
  have v : Prefix.Variant i s (perturb s st m es) := ⟨st,m,es,eq,rfl⟩
  exact ⟨_,done _ v,finished.replay st m es next,
    (finished.variant v).full (d.ready.variant v) lma can⟩

end Kernel.Proofs.Direct.UserInstr.Strings
