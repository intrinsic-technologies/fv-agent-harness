import Kernel.Proofs.UserInstrFarReturnsRet

namespace Kernel.Proofs.Direct.UserInstr.Iret
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Statement
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

def unblock (t : BusCpu) : BusCpu :=
  {t with Event_Blocked := {t.Event_Blocked with NMI_BLOCKED := false}}

namespace unblock
variable {s t u : BusCpu} {i : Fin 16}

theorem post (p : Post i (ramCpu s) t) : Post i (ramCpu s) (unblock t) :=
  ⟨p.system,p.masked,p.control,p.frame,p.reads,p.writes,p.uart,p.stores⟩

theorem controls (c : Controls s t) : Controls s (unblock t) :=
  ⟨c.pat,c.deft,c.fixed,c.base,c.mask,c.vmx,c.backed,fun _ => rfl⟩

theorem codeOK (c : CodeOK s t) : CodeOK s (unblock t) :=
  ⟨c.selector,c.flat,c.stack,c.code,c.data⟩

theorem debug (t : BusCpu) : RetainDebug t (unblock t) :=
  ⟨id,id,fun h => h.transfer rfl,fun _ => id,id,id,id,id,
    fun h => h.transfer rfl rfl rfl rfl,fun _ => id,id,id⟩

theorem continued (a : Continued s t) (user : t.CPL = 3) : Continued s (unblock t) := by
  have uf := a.user user
  have ne : t.CPL ≠ 0 := by rw [user]; decide
  exact ⟨a.mxcsrMask,a.active,a.aet,a.event,a.segments.transfer rfl rfl rfl rfl,
    fun _ => ⟨uf.ss,uf.stack,uf.descriptor,uf.high,uf.iopl,uf.vm,uf.sti,uf.concurrent⟩,
    fun bad => (ne bad).elim,a.debug.trans (debug t) id⟩

theorem fetch {r : Result Unit} (h : FetchExit i s r t) : FetchExit i s r (unblock t) := by
  cases h with
  | gap tag => exact .gap tag
  | ok post mode branch cs controls =>
    exact .ok (unblock.post post) (mode.of_cs_lma_eq rfl rfl) branch
      (fun h => codeOK (cs h)) (unblock.controls controls)
  | fault info vector debug active stack descriptor post user cs concurrent controls =>
    exact .fault info vector debug active stack descriptor (unblock.post post) user
      (codeOK cs) concurrent (unblock.controls controls)

theorem full {r : Result Unit} (user : t.CPL = 3) (h : FullExit i s r t) :
    FullExit i s r (unblock t) :=
  ⟨⟨fetch h.1.1,fun hr hc => ⟨(h.1.2 hr hc).code,(h.1.2 hr hc).data⟩⟩,
    fun hr => continued (h.2.1 hr) user,h.2.2⟩

theorem replay {es : List (String × String)} {m n : Ram} (h : ReplayWith es t u m n) :
    ReplayWith es (unblock t) (unblock u) m n :=
  ⟨h.trace,congrArg unblock h.cpu,h.uart,h.stores,h.bytes⟩

end unblock

variable [inst : Bindings] {s : BusCpu} {i : Fin 16} {esc keep : Bool} {c : Instruction_Context}
  {ip : Addr} {x : BitVec 8} {n j : Nat}

theorem Opcode.unblockFault (op : Opcode i s esc c ip x n j keep) (d : DecoderState inst i s)
    (u : Regs) (safe : SafeFlags s.RFLAGS u.flags) (e : MemEffect)
    (confined : UserAccess.Confined i e.stores) {err : Prefix.Error}
    (fault : UserAccess.DataFault err)
    (run : ∀ z, Prefix.Variant i s z →
      (decoder esc ip c).run (afterFetches z n) = some (.error err,unblock (u.apply (e.apply z)))) :
    FullReplay i s := by
  obtain ⟨info,rfl,hw,ne⟩ := fault.hardware
  have execute (z : BusCpu) (v : Prefix.Variant i s z) :
      Fetch_And_Execute.run z =
        some (.error (.raised (.Exception_Info info)),unblock (e.result u true z)) :=
    op.error v (run z v)
  refine ⟨_,_,execute s (.self i s),
    unblock.full d.ready.ready.user (e.exception u d.ready safe confined info hw ne),?_⟩
  intro st m es eq _
  have v : Prefix.Variant i s (perturb s st m es) := ⟨st,m,es,eq,rfl⟩
  exact ⟨_,execute _ v,unblock.replay (e.replay u true confined s st m es),
    unblock.full (d.ready.variant v).ready.user
      (e.exception u (d.ready.variant v) safe confined info hw ne)⟩

end Kernel.Proofs.Direct.UserInstr.Iret
