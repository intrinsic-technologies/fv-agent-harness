import Harness.Proofs.Transfer.Runs

set_option autoImplicit false
namespace JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate _root_.JobChannel.Harness
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

variable [DataModel σ] [StackModel σ]
variable {origin : X86.State σ} {p : Pipe} {a v : Word} {d b : Bytes} {rs : List Signal}

private theorem endOfBuffer (h : Here s 0x4d) (f : Frame origin s)
    (r : Regs p s (bump a d.length) 0) (c : Resident s.external a d) :
    Checked origin p a s d [] rs (transfer [] (rs.map Signal.outcome)) := by
  obtain ⟨u,path,zero⟩ := done h r
  have value : (dword u 10).setWidth 64 = 0 := by rw [dword,zero]; rfl
  obtain ⟨t,steps,exit,mem⟩ := finish path.dest (f.next path (by decide)) value
  rw [transfer_empty]
  exact .user ⟨path.steps.append steps,.inl (mem.trans path.mem)⟩ (.complete exit (by rw [mem,path.mem]; exact c))

private theorem failure (h : Here s 0x71) (f : Frame origin s) (c : Resident s.external a d) :
    Checked origin p a s d b rs ⟨[],b,.failed,rs.map Signal.outcome⟩ := by
  obtain ⟨u,e⟩ := ioError h
  have value : (dword u 10).setWidth 64 = 2 := by rw [dword,e.val]; rfl
  obtain ⟨t,steps,exit,mem⟩ := finish e.atNext (f.next e.seg (by decide)) value
  exact .user ⟨.cons e.step steps,.inl (mem.trans e.mem)⟩ (.failed exit (by rw [mem,e.mem]; exact c))

structure AtHead (origin : X86.State σ) (p : Pipe) (a : Word)
    (s : X86.State σ) (d b : Bytes) : Prop where
  here : Here s 0x4d
  frame : Frame origin s
  regs : Regs p s (bump a d.length) b.length
  size : b.length < 2^32
  content : Content p s.external a d b

omit [StackModel σ] in
theorem AtHead.askScoped (h : AtHead origin p a s d b) (live : b ≠ []) :
    ∃ t, Scoped origin s t 8 ∧ Request origin p a t d b := by
  obtain ⟨t,path,trap⟩ := CoreTransfer.ask h.here h.regs h.size live
  exact ⟨t,⟨path.steps,.inl path.mem⟩,request trap (h.frame.next path (by decide)) (by rw [path.mem]; exact h.content)⟩

private theorem iterate (h : AtHead origin p a s d b)
    (cont : ∀ t, Request origin p a t d b →
      Checked origin p a t d b rs (transfer b (rs.map Signal.outcome))) :
    Checked origin p a s d b rs (transfer b (rs.map Signal.outcome)) := by
  by_cases live : b = []
  · subst b
    exact endOfBuffer h.here h.frame h.regs h.content.so_far
  obtain ⟨t,path,call⟩ := h.askScoped live
  exact .user path (cont t call)

private theorem accepted (call : Request origin p a s d b)
    (ok : 0 < v.toInt ∧ v.toInt.toNat ≤ count b)
    (cont : ∀ t d b, Request origin p a t d b →
        Checked origin p a t d b rs (transfer b (rs.map Signal.outcome))) :
    Checked origin p a s d b (.reply v :: rs)
      (transfer b (.returned v.toInt :: rs.map Signal.outcome)) := by
  have test : valid v b = true := decide_eq_true ok
  have moved : delta v b = v.toInt.toNat := by rw [delta,ite_eq_left test]
  have le := delta_bound v b
  rw [moved] at le
  rw [transfer,ite_eq_right (by simpa using call.trap.live),ite_eq_left ok]
  refine Script.reply (n := v.toInt.toNat)
    (out := transfer (b.drop v.toInt.toNat) (rs.map Signal.outcome)) call moved.symm ?_
  intro w reply
  obtain ⟨u,path,regs⟩ := resume call.trap reply.resume
  rw [ite_eq_left test] at path
  rw [moved] at regs
  have stack := (reply.frame call.frame).next path (by decide)
  have size := call.trap.size
  refine .user ⟨path.steps,.inl path.mem⟩ (iterate ⟨path.dest,stack,?_,?_,?_⟩ (fun t => cont t _ _))
  · rw [List.length_append,List.length_take,Nat.min_eq_left le,bump_add]
    exact regs
  · rw [List.length_drop]; omega
  · rw [path.mem]
    exact reply.content call.content call.trap.regs.buf

private theorem rejected (call : Request origin p a s d b)
    (bad : ¬(0 < v.toInt ∧ v.toInt.toNat ≤ count b)) :
    Checked origin p a s d b (.reply v :: rs)
      (transfer b (.returned v.toInt :: rs.map Signal.outcome)) := by
  have test : valid v b ≠ true := by simpa [valid] using bad
  have zero : delta v b = 0 := by rw [delta,ite_eq_right test]
  rw [invalid_stops call.trap.live _ _ (by omega)]
  refine Script.reply (n := 0) (out := ⟨[],b,.failed,rs.map Signal.outcome⟩)
    call zero.symm ?_
  intro w reply
  obtain ⟨u,path,_⟩ := resume call.trap reply.resume
  rw [ite_eq_right test] at path
  have stack := (reply.frame call.frame).next path (by decide)
  refine .user ⟨path.steps,.inl path.mem⟩ (failure path.dest stack ?_)
  rw [path.mem]
  exact (reply.content call.content call.trap.regs.buf).so_far

theorem checkedAtTrap (rs : List Signal) (call : Request origin p a s d b) :
    Checked origin p a s d b rs (transfer b (rs.map Signal.outcome)) := by
  induction rs generalizing s d b with
  | nil =>
    rw [List.map_nil,transfer,ite_eq_right (by simpa using call.trap.live)]
    exact .waiting call
  | cons event rs ih =>
    cases event with
    | park =>
      rw [List.map_cons,Signal.outcome,park_preserves call.trap.live]
      exact .park call (ih call)
    | reply v =>
      by_cases ok : 0 < v.toInt ∧ v.toInt.toNat ≤ count b
      · exact accepted call ok (fun _ _ _ r => ih r)
      · exact rejected call ok

theorem transfer_checked (h : Here s 0) (room : StackSpace s) (args : Inputs p s a b)
    (buf : p.writes = true → Resident s.external a b ∧
       Resident (memStore s.external (pushAddr s) (gpr s 5)) a b) (rs : List Signal) :
    Checked s p a s [] b rs (transfer b (rs.map Signal.outcome)) := by
  obtain ⟨t,path,dest,frame,r,mem⟩ := enter h room args
  refine .user ⟨path,.inr ⟨rfl,mem⟩⟩ (iterate ⟨dest,frame,?_,args.small,?_⟩ (fun _ => checkedAtTrap rs))
  · rw [List.length_nil,bump_zero]; exact r
  · unfold Content
    rw [mem]
    split
    · next yes => exact (buf yes).2
    · exact .nil

theorem atTrap (rs : List Signal) (call : Request origin p a s d b) :
    Runs origin p a s d b rs (transfer b (rs.map Signal.outcome)) := by
  exact (checkedAtTrap rs call).plain

theorem transfer_correct (h : Here s 0) (room : StackSpace s) (args : Inputs p s a b)
    (buf : p.writes = true → Resident s.external a b ∧
       Resident (memStore s.external (pushAddr s) (gpr s 5)) a b) (rs : List Signal) :
    Runs s p a s [] b rs (transfer b (rs.map Signal.outcome)) := by
  exact (transfer_checked h room args buf rs).plain

end JobChannel.CoreTransfer
