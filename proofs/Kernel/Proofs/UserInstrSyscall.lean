import Kernel.Proofs.UserInstrOpcode

noncomputable section

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

variable {i : Fin 16} {s z : BusCpu} {n j : Nat} {ip : Addr}
  {c : Instruction_Context} {keep : Bool}

def entered (s : BusCpu) (n : Nat) (ip : Addr) :=
  SysTransition.enter (finishDecoded false (afterFetches s n)) ip

theorem FullReady.syscall (h : FullReady s) (lma : s.IA32_EFER.LMA = 1) (n : Nat) (ip : Addr) :
    FullExit i s (.ok ()) (entered s n ip) := by
  have u := h.ready.post (i := i) n
  have post : Post i (ramCpu s) (entered s n ip) :=
    ⟨u.system,(SysTransition.enter_masked _ _).trans h.masked.symm,.inr ⟨rfl,.inl rfl⟩,
      fun _ _ => rfl,u.reads,u.writes,h.ready.uart,by
        change ∀ x ∈ s.external.storesRev, _
        rw [h.ready.stores]
        intro x hx
        contradiction⟩
  have kernel : (entered s n ip).CPL ≠ 3 := by change (0 : Int) ≠ 3; decide
  exact ⟨⟨.ok post (SysTransition.enter_mode _ _ lma) (fun _ => rfl)
      (fun bad => (kernel bad).elim) ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ => id,id⟩,
      fun _ bad => (kernel bad).elim⟩,fun _ =>
    ⟨rfl,h.ready.active,rfl,rfl,h.segments.transfer rfl rfl rfl rfl,
      fun bad => (kernel bad).elim,fun _ => .syscall n ip rfl h.fields.high h.fields.stack,
      RetainDebug.trans (t := finishDecoded false (afterFetches s n))
        ⟨id,id,fun f => f.transfer rfl,fun _ => id,id,id,id,id,
      fun a => a.transfer rfl rfl rfl rfl,fun _ => id,id,id⟩
        (.syscall _ ip) (fun _ => h.ready.user)⟩, fun _ bad => (kernel bad).elim⟩

theorem Prefix.Variant.fixed (v : Prefix.Variant i s z) (j : Nat) :
    fixedPart (afterFetches z j) = fixedPart s := by
  obtain ⟨_,_,_,_,rfl⟩ := v
  rfl

theorem installed_transfer (msr : SysTransition.Installed s)
    (fixed : fixedPart z = fixedPart s) : SysTransition.Installed z :=
  ⟨(congrArg (fun t => t.IA32_EFER.SCE) fixed).trans msr.sce,
   (congrArg (·.IA32_STAR) fixed).trans msr.star,
   (congrArg (·.IA32_LSTAR) fixed).trans msr.lstar,
   (congrArg (·.IA32_FMASK) fixed).trans msr.mask⟩

variable [inst : Bindings]

private theorem syscall_locked (machine : Walk.Machine inst s) (flat : FlatCode64 s.CS)
    (ip : Addr) (c : Instruction_Context) (lock : c.lock_prefix_present = true) :
    (Decode_Legacy_1_Opcode_05 ip c).run s = (.error Prefix.ud,s) := by
  rw [decodeLegacy1Opcode05_run_of_syscall s ip c
    (in64BitMode_of_flatCode64 flat machine.lma) (features machine.env s)]
  have size : Data_Size_Of_Current_Mode.run s = (.ok 64,s) := by
    unfold Data_Size_Of_Current_Mode
    spec_bind_with (get_run s)
    spec_bind_with (flat.is64Bit s machine.lma)
    rfl
  unfold Instructions.SYSCALL
  spec_bind_with size
  rw [lock]
  rfl

private theorem syscall_dispatch (op : Opcode i s true c ip 5 n j keep)
    (mode : In64BitMode (afterFetches z j)) (v : Prefix.Variant i s z) :
    (decoder true ip c).run (afterFetches z n) =
      some ((Decode_Legacy_1_Opcode_05 ip c).run (afterFetches z j)) :=
  decodeLegacy1_run_of_opcode05 _ _ ip c op.legacy.1.1.2.1 mode (op.read z v)

private theorem syscall_enter (op : Opcode i s true c ip 5 n j keep)
    (h : FullReady s) (machine : Walk.Machine inst s) (msr : SysTransition.Installed s)
    (lock : c.lock_prefix_present = false) (v : Prefix.Variant i s z) :
    Fetch_And_Execute.run z = some (.ok (),entered z j (ip + 1)) := by
  have fixed := v.fixed j
  have hw := machine.transfer fixed
  have cs : (afterFetches z j).CS = s.CS := congrArg (·.CS) fixed
  have flat : FlatCode64 (afterFetches z j).CS := cs ▸ h.ready.flat
  have user : (afterFetches z j).CPL = 3 := (congrArg (·.CPL) fixed).trans h.ready.user
  have mode := in64BitMode_of_flatCode64 (s := afterFetches z j) flat hw.lma
  have enter := SysTransition.decode_syscall hw (installed_transfer msr fixed)
    user flat (features machine.env _) ip c lock
  have done := op.ok v ((syscall_dispatch op mode v).trans (congrArg some enter))
  rw [op.clear rfl] at done
  exact done

theorem Opcode.syscall (op : Opcode i s true c ip 5 n j keep)
    (h : FullReady s) (machine : Walk.Machine inst s) (msr : SysTransition.Installed s) :
    FullReplay i s := by
  cases lock : c.lock_prefix_present with
  | true =>
    apply op.ud h
    intro z v
    have fixed := v.fixed j
    have hw := machine.transfer fixed
    have cs : (afterFetches z j).CS = s.CS := congrArg (·.CS) fixed
    have flat : FlatCode64 (afterFetches z j).CS := cs ▸ h.ready.flat
    have mode := in64BitMode_of_flatCode64 (s := afterFetches z j) flat hw.lma
    exact (syscall_dispatch op mode v).trans (congrArg some (syscall_locked hw flat ip c lock))
  | false =>
    have run (z : BusCpu) (v : Prefix.Variant i s z) := syscall_enter op h machine msr lock v
    refine ⟨.ok (),_,run s (.self i s),h.syscall machine.lma j _,?_⟩
    intro st m es eq _
    have v : Prefix.Variant i s (perturb s st m es) := ⟨st,m,es,eq,rfl⟩
    exact ⟨_,run _ v,⟨rfl,rfl,rfl,rfl,fun _ same => same⟩,
      (h.variant v).syscall (machine.transfer (v.fixed j)).lma j _⟩

end Kernel.Proofs.Direct.UserInstr
