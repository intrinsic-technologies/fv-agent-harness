import Harness.Proofs.ToolsEffectsOps
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.MovStore
set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

namespace JobChannel.HTTPS.Agent.ToolsEffects
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.HTTPS.Agent.ToolsElf
open JobChannel.Controller (word natWord natWord32 widen32 shrink32)
open _root_.JobChannel.Harness (Frame literal)
open _root_.JobChannel.Harness.Tools (Action UnderWork)
open _root_.JobChannel.Harness.Workspace (Attempt Choices Request)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

private theorem at1d17 (h : Cursor body1c35 origin s 0x1d17) :
    ∃ t, Cursor body1c35 origin t 0x1d1b ∧
      gpr t = setReg (gpr s) 6 ((gpr s 5 + (-0x80#64))) := by
  obtain ⟨t,go,e⟩ := exec h 0x1d1b
    (lea_r64_effect_step 0x100001d17 0x48 (by decide) 6 (.base 5 (.d8 0x80)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001d17 0x48 (by decide) 6 (.base 5 (.d8 0x80)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem statusPtr (h : Binary.Site body1c35 s 0x1d17) :
    ∃ t, Cursor body1c35 s t 0x1d1b ∧
      gpr t 6 = gpr s 5 + (-128#64) := by
  obtain ⟨a0,p0,e0⟩ := at1d17 h.start
  refine ⟨a0,p0,?_⟩
  simp only [e0,setReg]
  exact rfl

section
omit [Bindings]

theorem execData :
    fileWord 0xc0a0 = 0x1000031f4 ∧ fileWord 0xc0a8 = 0x10002c0d0 ∧
    fileWord 0xc0b0 = 0 ∧ literalAt 0x31f4 "tinycc" ∧
    literalAt 0x317f "/work/bin/tinycc" ∧
    literalAt 0x30a1 "[pid " ∧ literalAt 0x3045 " killed by signal " ∧
    literalAt 0x3288 " exited with status " ∧ literalAt 0x317c "]\n" ∧
    literalAt 0x32b3 "execve failed: " := by
  unfold literalAt
  decide +kernel

end
section
variable [DataModel σ] [Separate σ] {fp : Word} {i j k : Nat}

def slotAt (fp : Word) (k : Nat) := fp + (-word k)

end

section
variable [DataModel σ] [StackModel σ]

end

section
omit [Bindings]

def trapScan : List Nat :=
  scanTraps fullCode.bytes 0x1030 ++ scanTraps installer.bytes 0x1750 ++
  scanTraps body18a0.bytes 0x18a0 ++ scanTraps body19ce.bytes 0x19ce ++
  scanTraps body1b4c.bytes 0x1b4c ++ scanTraps body1c35.bytes 0x1c35 ++
  scanTraps body1d87.bytes 0x1d87 ++ scanTraps body1e7f.bytes 0x1e7f ++
  scanTraps body2000.bytes 0x2000 ++ scanTraps body209a.bytes 0x209a ++
  scanTraps installCode.bytes 0x21d0 ++ scanTraps wrapperCode.bytes 0x2250

theorem allTrapSites : trapScan = trapSites := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩ := trapInventory
  unfold trapScan
  rw [a,b,c,d,e,f,g,h,i,j,k,l]
  rfl

def DescriptorOK (q : Resources) (n x y : Word) : Prop :=
  (n ∈ [0,1,5,11,28] → x ≠ 0) ∧
  (n ∈ [0,5,11,28] → 2 ≤ x.toNat) ∧
  (n = 28 → x = q.wr.signExtend 64 ∧ (y = 1 ∨ y = 2)) ∧
  (n = 1 → x = q.fd ∨ x = 1)

private theorem fdBound {x : BitVec 32} (h : 2 ≤ x.toNat)
    (e : x.signExtend 64 = x.setWidth 64) : 2 ≤ (x.signExtend 64).toNat := by
  rw [e,BitVec.toNat_setWidth,Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
  exact h

theorem descriptors {q : Resources} {n x y z w : Word} (fresh : q.Fresh)
    (h : Permitted q n x y z w) : DescriptorOK q n x y := by
  obtain ⟨file,rd,wr,_,er,ew⟩ := fresh
  have readEnd := fdBound rd er
  have writeEnd := fdBound wr ew
  have nz (v : Word) (hv : 2 ≤ v.toNat) : v ≠ 0 := by
    intro eq; rw [eq] at hv; exact (by decide : ¬ 2 ≤ (0 : Word).toNat) hv
  have f := nz _ file
  have r := nz _ readEnd
  have d := nz _ writeEnd
  cases h with
  | pair p =>
    cases p with
    | dup a b c => subst n x; simp [DescriptorOK,writeEnd]; exact ⟨d,c⟩
    | _ => subst n; simp [DescriptorOK]
  | write a b =>
    subst n
    rcases b with rfl|rfl <;> simp [DescriptorOK] <;> assumption
  | close a b =>
    subst n
    rcases b with rfl|rfl|rfl <;> simp [DescriptorOK,file,readEnd,writeEnd] <;> assumption
  | read a b _ _ =>
    subst n
    rcases b with rfl|rfl <;> simp [DescriptorOK,file,readEnd] <;> assumption
  | listDir a b _ _ => subst n x; simp [DescriptorOK,file]; exact f
  | _ => subst n; simp [DescriptorOK]

end

def recordSite (i : Nat) (xs : List Nat) := if i ∈ visible then i :: xs else xs

inductive Schedule (initial : List Nat) : List Nat → List Nat → Prop where
  | start : Schedule initial [] initial
  | emit {xs allowed i} : Schedule initial xs allowed → i ∈ allowed →
      Schedule initial (i :: xs) (following i)

section
omit [Bindings] translation events [MemoryModel σ]

private theorem Included.subset {xs ys : List Nat} (h : Included xs ys) : xs ⊆ ys := by
  intro a mem
  exact List.contains_iff_mem.mp (List.all_eq_true.mp h _ mem)

private theorem offsetSmall (i : Nat) (hi : i < 0x2324) : indexOfPc (pcAt i) = i := by
  change (0x100000000 + i % 2^64) % 2^64 % 2^32 = i
  omega

private theorem resumeFlow {i j : Nat} (edge : Continuation i j)
    (ret : t.RIP = pcAt j) : Progress i s t := by
  unfold Progress
  rw [ret,offsetSmall _ (by cases edge <;> decide)]
  cases edge <;> first | rfl | exact ⟨rfl,rfl⟩

def OrderedAt (initial xs : List Nat) (s : X86.State σ) : Prop :=
  ∃ allowed, Schedule initial xs allowed ∧ frontier (indexOfPc s.RIP) s ⊆ allowed

private theorem OrderedAt.move {initial xs : List Nat} {i : Nat} (o : OrderedAt initial xs s)
    (ip : indexOfPc s.RIP = i) (flow : Progress i s t) :
    OrderedAt initial (recordSite i xs) t := by
  obtain ⟨allowed,history,enabled⟩ := o
  rw [ip] at enabled
  unfold Progress at flow
  unfold recordSite
  by_cases seen : i ∈ visible
  · rw [ite_eq_left seen] at flow ⊢
    rw [flow.1] at enabled
    exact ⟨_,history.emit (enabled List.mem_cons_self),flow.2.subset⟩
  rw [ite_eq_right seen] at flow ⊢
  exact ⟨_,history,fun _ mem => enabled (flow.subset mem)⟩

end

section
variable [DataModel σ] [StackModel σ] {wide : 0x100100000 ≤ memoryLimit σ}
  {q : Resources} {xs initial : List Nat}

inductive Prefix (wide : 0x100100000 ≤ memoryLimit σ) (initial : List Nat) :
    Resources → X86.State σ → List Nat → Prop where
  | start {q : Resources} {s : X86.State σ} (start : Reach wide q s)
      (entry : frontier (indexOfPc s.RIP) s = initial) : Prefix wide initial q s []
  | cpu {s t : X86.State σ} {q : Resources} {xs : List Nat} (before : Prefix wide initial q s xs)
      (ins : Startup.Site σ) (member : ins ∈ (instructions (σ := σ) wide).map Certificate.instr)
      (ip : s.RIP = pcAt ins.start) (mapped : Mapped image s) (ready : ReadyToStep s)
      (access : ins.pre s) (stack : Slots q ins.start s)
      (step : stepTo s t) : Prefix wide initial q t (recordSite ins.start xs)
  | resume {s t : X86.State σ} {q : Resources} {xs : List Nat} {i j : Nat} (before : Prefix wide initial q s xs)
      (edge : Continuation i j) (ip : s.RIP = pcAt i) (ret : t.RIP = pcAt j)
      (abi : Saved i s t) (fresh : (advance q i (gpr t 0)).Fresh) :
      Prefix wide initial (advance q i (gpr t 0)) t (recordSite i xs)

theorem Prefix.sound (h : Prefix wide initial q s xs) :
    Reach wide q s ∧ OrderedAt initial xs s := by
  induction h with
  | start start entry => exact ⟨start,_,.start,by rw [entry]; exact fun _ h => h⟩
  | @cpu s t q xs _ ins member ip mapped ready access stack go ih =>
    refine ⟨.cpu ih.1 ins member ip mapped ready access stack go,?_⟩
    obtain ⟨cert,_,rfl⟩ := List.mem_map.mp member
    obtain ⟨u,st,_,post⟩ := cert.placed s mapped ready access
    cases CoreTransfer.deterministic go st
    exact ih.2.move (by rw [ip,offsetSmall _ cert.bound]) (cert.flow _ _ post)
  | @resume s t q xs i j _ edge ip ret abi fresh ih =>
    refine ⟨.resume ih.1 edge ip ret abi fresh,ih.2.move ?_ (resumeFlow edge ret)⟩
    rw [ip,offsetSmall _ (by cases edge <;> decide)]

def firstSite : Harness.Tool → Nat
  | .listDir => 0x1a42
  | .readFile => 0x1d9a
  | .writeFile => 0x1929
  | .stat => 0x1b5c
  | .chmod => 0x1f92
  | .rename => 0x19e1
  | .run => 0x1c43

theorem selectedPrefix (h : Reach wide q s) (tag : Harness.Tool)
    (ip : s.RIP = pcAt (target tag)) : Prefix wide [firstSite tag] q s [] := by
  apply Prefix.start h
  rw [ip]
  cases tag <;> rfl

theorem setupPrefix (h : Reach wide q s) (ip : s.RIP = pcAt 0x1750) :
    Prefix wide [0x182a,0x185c] q s [] := by
  apply Prefix.start h
  rw [ip]
  rfl
end
section
omit [Bindings]

def surface (i : Nat) (xs : List Nat) : List Nat :=
  if i ∈ [0x1929,0x1944,0x1954,0x19e1,0x1a42,0x1a8a,0x1b17,0x1b5c,0x1c56,0x1d9a,0x1dc8,0x1e07,0x1ee8,0x1f92,0x2141] then
    (if i = 0x1dc8 then 0x1ee8 else i) :: xs
  else xs

def offsets (xs : List Nat) : List Nat := xs.foldr surface []

inductive Phase : Harness.Tool → List Nat → List Nat → Prop where
  | startlistDir : Phase .listDir [] [0x1a42]
  | startreadFile : Phase .readFile [] [0x1d9a]
  | startwriteFile : Phase .writeFile [] [0x1929]
  | startstat : Phase .stat [] [0x1b5c]
  | startchmod : Phase .chmod [] [0x1f92]
  | startrename : Phase .rename [] [0x19e1]
  | startrun : Phase .run [] [0x1c43,0x1c56,0x225d]
  | listing (k : Nat) : Phase .listDir (List.replicate k 0x1a8a ++ [0x1a42]) [0x1a8a,0x1b17]
  | listed (k : Nat) : Phase .listDir (0x1b17 :: (List.replicate k 0x1a8a ++ [0x1a42])) []
  | reading (k : Nat) : Phase .readFile (List.replicate k 0x1e07 ++ [0x1d9a]) [0x1dc8,0x1e07,0x1ee8]
  | read (k : Nat) : Phase .readFile (0x1ee8 :: (List.replicate k 0x1e07 ++ [0x1d9a])) []
  | writing : Phase .writeFile [0x1929] [0x1944]
  | wrote : Phase .writeFile [0x1944,0x1929] [0x1072,0x10a4,0x1954]
  | closed : Phase .writeFile [0x1954,0x1944,0x1929] []
  | stat : Phase .stat [0x1b5c] [0x225d]
  | chmod : Phase .chmod [0x1f92] [0x225d]
  | rename : Phase .rename [0x19e1] [0x225d]
  | fork : Phase .run [0x1c56] [0x1c6d,0x1cb1,0x1cc7,0x1d0e,0x1d2d,0x1ff2,0x20a3,0x20b3,0x20cb,0x20df,0x20f0,0x2141,0x225d]
  | exec : Phase .run [0x2141,0x1c56] [0x1072,0x10a4,0x21b2,0x21c1]

private theorem Phase.step {tag : Harness.Tool} {xs left : List Nat} {i : Nat}
    (h : Phase tag xs left) (hit : i ∈ left) :
    ∃ next, Phase tag (surface i xs) next ∧ following i ⊆ next := by
  cases h with
  | startlistDir =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl
    · exact ⟨_,.listing 0,(show Included [0x1a8a] [0x1a8a,0x1b17] from rfl).subset⟩
  | startreadFile =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl
    · exact ⟨_,.reading 0,(show Included [0x1e07] [0x1dc8,0x1e07,0x1ee8] from rfl).subset⟩
  | startwriteFile =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl
    · exact ⟨_,.writing,(show Included [0x1944] [0x1944] from rfl).subset⟩
  | startstat =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl
    · exact ⟨_,.stat,(show Included [0x225d] [0x225d] from rfl).subset⟩
  | startchmod =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl
    · exact ⟨_,.chmod,(show Included [0x225d] [0x225d] from rfl).subset⟩
  | startrename =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl
    · exact ⟨_,.rename,(show Included [0x225d] [0x225d] from rfl).subset⟩
  | startrun =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl
    · exact ⟨_,.startrun,(show Included [0x1c56,0x225d] [0x1c43,0x1c56,0x225d] from rfl).subset⟩
    · exact ⟨_,.fork,(show Included [0x1c6d,0x20a3] [0x1c6d,0x1cb1,0x1cc7,0x1d0e,0x1d2d,0x1ff2,0x20a3,0x20b3,0x20cb,0x20df,0x20f0,0x2141,0x225d] from rfl).subset⟩
    · exact ⟨_,.startrun,(show Included [] [0x1c43,0x1c56,0x225d] from rfl).subset⟩
  | listing k =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl
    · exact ⟨_,.listing (k+1),(show Included [0x1a8a,0x1b17] [0x1a8a,0x1b17] from rfl).subset⟩
    · exact ⟨_,.listed k,(show Included [] [] from rfl).subset⟩
  | listed k =>
    contradiction
  | reading k =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl
    · exact ⟨_,.read k,(show Included [] [] from rfl).subset⟩
    · exact ⟨_,.reading (k+1),(show Included [0x1dc8,0x1e07,0x1ee8] [0x1dc8,0x1e07,0x1ee8] from rfl).subset⟩
    · exact ⟨_,.read k,(show Included [] [] from rfl).subset⟩
  | read k =>
    contradiction
  | writing =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl
    · exact ⟨_,.wrote,(show Included [0x1072,0x1954] [0x1072,0x10a4,0x1954] from rfl).subset⟩
  | wrote =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl
    · exact ⟨_,.wrote,(show Included [0x1072,0x10a4] [0x1072,0x10a4,0x1954] from rfl).subset⟩
    · exact ⟨_,.wrote,(show Included [0x1072,0x10a4] [0x1072,0x10a4,0x1954] from rfl).subset⟩
    · exact ⟨_,.closed,(show Included [] [] from rfl).subset⟩
  | closed =>
    contradiction
  | stat =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl
    · exact ⟨_,.stat,(show Included [] [0x225d] from rfl).subset⟩
  | chmod =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl
    · exact ⟨_,.chmod,(show Included [] [0x225d] from rfl).subset⟩
  | rename =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl
    · exact ⟨_,.rename,(show Included [] [0x225d] from rfl).subset⟩
  | fork =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,.fork,(show Included [0x1cc7,0x1ff2] [0x1c6d,0x1cb1,0x1cc7,0x1d0e,0x1d2d,0x1ff2,0x20a3,0x20b3,0x20cb,0x20df,0x20f0,0x2141,0x225d] from rfl).subset⟩
    · exact ⟨_,.fork,(show Included [0x1cc7] [0x1c6d,0x1cb1,0x1cc7,0x1d0e,0x1d2d,0x1ff2,0x20a3,0x20b3,0x20cb,0x20df,0x20f0,0x2141,0x225d] from rfl).subset⟩
    · exact ⟨_,.fork,(show Included [0x1cb1,0x1cc7,0x1d0e] [0x1c6d,0x1cb1,0x1cc7,0x1d0e,0x1d2d,0x1ff2,0x20a3,0x20b3,0x20cb,0x20df,0x20f0,0x2141,0x225d] from rfl).subset⟩
    · exact ⟨_,.fork,(show Included [0x1d2d] [0x1c6d,0x1cb1,0x1cc7,0x1d0e,0x1d2d,0x1ff2,0x20a3,0x20b3,0x20cb,0x20df,0x20f0,0x2141,0x225d] from rfl).subset⟩
    · exact ⟨_,.fork,(show Included [0x1d2d] [0x1c6d,0x1cb1,0x1cc7,0x1d0e,0x1d2d,0x1ff2,0x20a3,0x20b3,0x20cb,0x20df,0x20f0,0x2141,0x225d] from rfl).subset⟩
    · exact ⟨_,.fork,(show Included [] [0x1c6d,0x1cb1,0x1cc7,0x1d0e,0x1d2d,0x1ff2,0x20a3,0x20b3,0x20cb,0x20df,0x20f0,0x2141,0x225d] from rfl).subset⟩
    · exact ⟨_,.fork,(show Included [0x20b3] [0x1c6d,0x1cb1,0x1cc7,0x1d0e,0x1d2d,0x1ff2,0x20a3,0x20b3,0x20cb,0x20df,0x20f0,0x2141,0x225d] from rfl).subset⟩
    · exact ⟨_,.fork,(show Included [0x20cb,0x20df,0x225d] [0x1c6d,0x1cb1,0x1cc7,0x1d0e,0x1d2d,0x1ff2,0x20a3,0x20b3,0x20cb,0x20df,0x20f0,0x2141,0x225d] from rfl).subset⟩
    · exact ⟨_,.fork,(show Included [0x20df,0x20f0,0x2141,0x225d] [0x1c6d,0x1cb1,0x1cc7,0x1d0e,0x1d2d,0x1ff2,0x20a3,0x20b3,0x20cb,0x20df,0x20f0,0x2141,0x225d] from rfl).subset⟩
    · exact ⟨_,.fork,(show Included [] [0x1c6d,0x1cb1,0x1cc7,0x1d0e,0x1d2d,0x1ff2,0x20a3,0x20b3,0x20cb,0x20df,0x20f0,0x2141,0x225d] from rfl).subset⟩
    · exact ⟨_,.fork,(show Included [0x2141] [0x1c6d,0x1cb1,0x1cc7,0x1d0e,0x1d2d,0x1ff2,0x20a3,0x20b3,0x20cb,0x20df,0x20f0,0x2141,0x225d] from rfl).subset⟩
    · exact ⟨_,.exec,(show Included [0x21b2] [0x1072,0x10a4,0x21b2,0x21c1] from rfl).subset⟩
    · exact ⟨_,.fork,(show Included [] [0x1c6d,0x1cb1,0x1cc7,0x1d0e,0x1d2d,0x1ff2,0x20a3,0x20b3,0x20cb,0x20df,0x20f0,0x2141,0x225d] from rfl).subset⟩
  | exec =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl|rfl
    · exact ⟨_,.exec,(show Included [0x1072,0x10a4] [0x1072,0x10a4,0x21b2,0x21c1] from rfl).subset⟩
    · exact ⟨_,.exec,(show Included [0x1072,0x10a4] [0x1072,0x10a4,0x21b2,0x21c1] from rfl).subset⟩
    · exact ⟨_,.exec,(show Included [0x1072,0x21c1] [0x1072,0x10a4,0x21b2,0x21c1] from rfl).subset⟩
    · exact ⟨_,.exec,(show Included [] [0x1072,0x10a4,0x21b2,0x21c1] from rfl).subset⟩

theorem phases {tag : Harness.Tool} {xs next : List Nat}
    (h : Schedule [firstSite tag] xs next) :
    ∃ left, Phase tag (offsets xs) left ∧ next ⊆ left := by
  induction h with
  | start =>
    cases tag with
    | listDir => exact ⟨_,.startlistDir,(show Included [0x1a42] [0x1a42] from rfl).subset⟩
    | readFile => exact ⟨_,.startreadFile,(show Included [0x1d9a] [0x1d9a] from rfl).subset⟩
    | writeFile => exact ⟨_,.startwriteFile,(show Included [0x1929] [0x1929] from rfl).subset⟩
    | stat => exact ⟨_,.startstat,(show Included [0x1b5c] [0x1b5c] from rfl).subset⟩
    | chmod => exact ⟨_,.startchmod,(show Included [0x1f92] [0x1f92] from rfl).subset⟩
    | rename => exact ⟨_,.startrename,(show Included [0x19e1] [0x19e1] from rfl).subset⟩
    | run => exact ⟨_,.startrun,(show Included [0x1c43] [0x1c43,0x1c56,0x225d] from rfl).subset⟩

  | emit _ hit ih =>
    obtain ⟨_,ph,sub⟩ := ih
    exact ph.step (sub hit)

def offsetOps (a : Action) (chunks : List Nat) (i : Nat) : List Harness.Workspace.Op :=
  let p := Harness.Workspace.work a.first
  match i with
  | 0x1a42 | 0x1d9a => [.openFile 2 p {} 0]
  | 0x1a8a => [.listDir 2]
  | 0x1e07 => [.read 2 8192]
  | 0x1b17 | 0x1ee8 | 0x1954 => [.close 2]
  | 0x1929 => [.openFile 2 p ⟨false,true,true,true,false⟩ 420]
  | 0x1944 => (writeLoop chunks a.value).1.map Attempt.op
  | 0x1b5c => [.stat p]
  | 0x1f92 => (checkedMode a.value).toList.map fun m => .chmod p m
  | 0x19e1 => a.second.toList.map fun dest => .rename p (Harness.Workspace.work dest)
  | 0x1c56 => [.fork 0]
  | 0x2141 => [.exec Harness.Workspace.compiler (Harness.Workspace.argv a)]
  | _ => []

def opTrace (a : Action) (chunks : List Nat) (xs : List Nat) : List Harness.Workspace.Op :=
  (offsets xs).reverse.flatMap (offsetOps a chunks)

def opOrder (a : Action) (chunks : List Nat) (k : Nat) :=
  (Harness.Workspace.invoke a {chunks := chunks, reads := k}).map Attempt.op

private theorem replicated {α β : Type} (g : α → List β) (x : α) (y : β)
    (eq : g x = [y]) (k : Nat) :
    (List.replicate k x).flatMap g = List.replicate k y := by
  induction k with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,List.flatMap_cons,eq,ih,List.replicate_succ]; rfl

theorem operationOrder (a : Action) (chunks : List Nat) {xs next : List Nat}
    (h : Schedule [firstSite a.tool] xs next) :
    ∃ k, opTrace a chunks xs <+: opOrder a chunks k := by
  obtain ⟨_,ph,_⟩ := phases h
  unfold opTrace opOrder
  generalize offsets xs = out at ph ⊢
  generalize tag : a.tool = tool at ph
  cases ph with
  | startlistDir =>
    exact ⟨0,_,rfl⟩
  | startreadFile =>
    exact ⟨0,_,rfl⟩
  | startwriteFile =>
    exact ⟨0,_,rfl⟩
  | startstat =>
    exact ⟨0,_,rfl⟩
  | startchmod =>
    exact ⟨0,_,rfl⟩
  | startrename =>
    exact ⟨0,_,rfl⟩
  | startrun =>
    exact ⟨0,_,rfl⟩
  | listing k =>
    refine ⟨k,?_⟩
    rw [Harness.Workspace.invoke,tag]
    simp only [List.reverse_cons,List.reverse_append,List.reverse_replicate,List.flatMap_append,
      replicated (offsetOps a chunks) 0x1a8a (.listDir 2) rfl,Harness.Workspace.browse,
      ↓reduceIte,List.append_nil,List.map_cons,List.map_append,List.map_replicate]
    exact ⟨[.close 2],rfl⟩
  | listed k =>
    refine ⟨k,?_⟩
    rw [Harness.Workspace.invoke,tag]
    simp only [List.reverse_cons,List.reverse_append,List.reverse_replicate,List.flatMap_append,
      replicated (offsetOps a chunks) 0x1a8a (.listDir 2) rfl,Harness.Workspace.browse,
      ↓reduceIte,List.append_nil,List.map_cons,List.map_append,List.map_replicate]
    exact ⟨[],by rw [List.append_nil]; rfl⟩
  | reading k =>
    refine ⟨k,?_⟩
    rw [Harness.Workspace.invoke,tag]
    simp only [List.reverse_cons,List.reverse_append,List.reverse_replicate,List.flatMap_append,
      replicated (offsetOps a chunks) 0x1e07 (.read 2 8192) rfl,Harness.Workspace.browse,
      ↓reduceIte,List.append_nil,List.map_cons,List.map_append,List.map_replicate]
    exact ⟨[.close 2],rfl⟩
  | read k =>
    refine ⟨k,?_⟩
    rw [Harness.Workspace.invoke,tag]
    simp only [List.reverse_cons,List.reverse_append,List.reverse_replicate,List.flatMap_append,
      replicated (offsetOps a chunks) 0x1e07 (.read 2 8192) rfl,Harness.Workspace.browse,
      ↓reduceIte,List.append_nil,List.map_cons,List.map_append,List.map_replicate]
    exact ⟨[],by rw [List.append_nil]; rfl⟩
  | writing =>
    refine ⟨0,?_⟩
    rw [Harness.Workspace.invoke,tag]
    exact ⟨(Harness.Workspace.writeFull a.value chunks).1.map Attempt.op ++ [.close 2],by simp [Harness.Workspace.replace]; rfl⟩
  | wrote =>
    refine ⟨0,?_⟩
    rw [Harness.Workspace.invoke,tag]
    simp only [List.reverse_cons,List.reverse_nil,List.flatMap_append,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.nil_append,offsetOps,writeLoop_exact,Harness.Workspace.replace,
      List.map_cons]
    exact ⟨[.close 2],by simp; rfl⟩
  | closed =>
    refine ⟨0,?_⟩
    rw [Harness.Workspace.invoke,tag]
    simp only [List.reverse_cons,List.reverse_nil,List.flatMap_append,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.nil_append,offsetOps,writeLoop_exact,Harness.Workspace.replace,
      List.map_cons]
    exact ⟨[],by simp; rfl⟩
  | stat =>
    refine ⟨0,?_⟩
    rw [Harness.Workspace.invoke,tag]
    exact ⟨[],by rw [List.append_nil]; rfl⟩
  | chmod =>
    refine ⟨0,?_⟩
    rw [Harness.Workspace.invoke,tag]
    cases eq : checkedMode a.value <;> simp [offsetOps,← checkedMode_exact,eq]
  | rename =>
    refine ⟨0,?_⟩
    rw [Harness.Workspace.invoke,tag]
    cases eq : a.second <;> simp [offsetOps,eq]
  | fork =>
    refine ⟨0,?_⟩
    rw [Harness.Workspace.invoke,tag]
    exact ⟨[.exec Harness.Workspace.compiler (Harness.Workspace.argv a)],rfl⟩
  | exec =>
    refine ⟨0,?_⟩
    rw [Harness.Workspace.invoke,tag]
    exact ⟨[],by rw [List.append_nil]; rfl⟩

end

structure Buffers (s : X86.State σ) : Prop where
  file : ∀ e ∈ manifest, gpr s 7 = pcAt e.addr →
    Resident s.external (gpr s 7) (e.path.bytes ++ [0])
  parent : gpr s 0 = 12 → ∃ e ∈ manifest, ∃ b ∈ delimiters e.path.bytes,
    Resident s.external 0x10002c0d0 (b ++ [0])
  first : gpr s 0 ∈ [4,8,10,15,23] →
    (gpr s 7 = 0x10002c0d0 ∨ gpr s 0 = 23) →
    ∃ f a, Harness.Tools.prepare f = some a ∧
      Resident s.external 0x10002c0d0 (a.first.bytes ++ [0]) ∧
      (gpr s 0 = 15 → a.tool = .rename ∧ ∀ p, a.second = some p →
        Resident s.external 0x100040220 (p.bytes ++ [0]))

def Within (m : σ) (ptr : Word) : Prop :=
  ∃ tag p, UnderWork tag p ∧ Resident m ptr (encodeName (Harness.Workspace.work p) ++ [0])

def PathDiscipline (s : X86.State σ) : Prop :=
  (gpr s 0 ∈ [4,8,10,12,15,23] → Within s.external (gpr s 7)) ∧
  (gpr s 0 = 15 → Within s.external (gpr s 6)) ∧
  (gpr s 0 = 23 → Within s.external 0x10002c0d0)

section
omit [Bindings] translation events [MemoryModel σ]

private theorem Buffers.pinned (b : Buffers s) (h : PinnedPath (gpr s 7)) :
    Within s.external (gpr s 7) := by
  obtain ⟨e,mem,ptr⟩ := h
  exact ⟨.writeFile,e.path,(manifestSafe e mem).2.1,b.file e mem ptr⟩

private theorem Buffers.primary (b : Buffers s) (n : gpr s 0 ∈ [4,8,10,15,23])
    (x : gpr s 7 = 0x10002c0d0 ∨ gpr s 0 = 23) :
    Within s.external 0x10002c0d0 := by
  obtain ⟨f,a,ok,src,_⟩ := b.first n x
  exact ⟨a.tool,a.first,(Harness.Tools.prepare_safe ok).first.2,src⟩

private theorem Buffers.destination (b : Buffers s) (n : gpr s 0 = 15) (x : gpr s 7 = 0x10002c0d0) :
    Within s.external 0x100040220 := by
  obtain ⟨f,a,ok,_,dst⟩ := b.first (by rw [n]; decide) (.inl x)
  obtain ⟨tag,resident⟩ := dst n
  have good := (Harness.Tools.prepare_safe ok).second
  rw [ite_eq_left tag] at good
  obtain ⟨p,eq,_,valid⟩ := good
  exact ⟨.rename,p,valid,resident p eq⟩

private theorem Buffers.directory (b : Buffers s) (n : gpr s 0 = 12) :
    Within s.external 0x10002c0d0 := by
  obtain ⟨e,mem,name,delimiter,resident⟩ := b.parent n
  rw [(manifestSafe e mem).2.2.2] at delimiter
  split at delimiter
  · cases List.mem_singleton.mp delimiter
    exact ⟨.writeFile,⟨[literal "bin"]⟩,by decide,resident⟩
  · contradiction

theorem paths {q : Resources}
    (h : Permitted q (gpr s 0) (gpr s 7) (gpr s 6) (gpr s 2) (gpr s 10)) (b : Buffers s) :
    PathDiscipline s := by
  have ordinary (n : gpr s 0 ∈ [4,8,10]) (x : gpr s 7 = 0x10002c0d0) :
      PathDiscipline s := by
    have sub : [4,8,10] ⊆ ([4,8,10,15,23] : List Word) := by decide
    have path := b.primary (sub n) (.inl x)
    refine ⟨fun _ => x.symm ▸ path,?_,?_⟩
    · intro e; rw [e] at n; exact False.elim ((by decide : (15 : Word) ∉ [4,8,10]) n)
    · intro e; rw [e] at n; exact False.elim ((by decide : (23 : Word) ∉ [4,8,10]) n)
  have installed (n : gpr s 0 = 4 ∨ gpr s 0 = 10) (pin : PinnedPath (gpr s 7)) :
      PathDiscipline s := by
    refine ⟨fun _ => b.pinned pin,?_,?_⟩ <;> rcases n with n|n <;> rw [n] <;> simp
  cases h with
  | pair p =>
    cases p with
    | mkdir n x _ =>
      refine ⟨fun _ => x.symm ▸ b.directory n,?_,?_⟩ <;> rw [n] <;> simp
    | stat n x | chmod n x _ => exact ordinary (by rw [n]; decide) x
    | rename n x y =>
      refine ⟨fun _ => x.symm ▸ b.primary (by rw [n]; decide) (.inl x),
        fun _ => y.symm ▸ b.destination n x,?_⟩
      rw [n]; simp
    | install n pin => exact installed (.inr n) pin
    | pipe n _ | dup n _ _ => unfold PathDiscipline; rw [n]; simp
  | browse n x _ _ | content n x _ _ => exact ordinary (by rw [n]; decide) x
  | install n pin _ => exact installed (.inl n) pin
  | exec n x =>
    have pin : PinnedPath (gpr s 7) :=
      ⟨⟨0x317f,⟨[literal "bin",literal "tinycc"]⟩,493,0x47000, 0x68320⟩,List.mem_cons_self,x⟩
    refine ⟨fun _ => b.pinned pin,?_,fun _ => b.primary (by rw [n]; decide) (.inr n)⟩
    rw [n]; simp
  | read n _ _ _ | write n _ | close n _ | listDir n _ _ _ | fork n | wait n _ _ _
  | exit n _ | poll n _ _ => unfold PathDiscipline; rw [n]; simp

end

section
variable [DataModel σ] [StackModel σ] {wide : 0x100100000 ≤ memoryLimit σ}
  {q : Resources} {initial xs : List Nat}

def AtSyscall (s : X86.State σ) : Prop := ∃ i ∈ trapScan, s.RIP = pcAt i

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] [StackModel σ] in
private theorem AtSyscall.location (h : AtSyscall s) :
    indexOfPc s.RIP ∈ trapSites ∧ frontier (indexOfPc s.RIP) s = [indexOfPc s.RIP] := by
  obtain ⟨i,mem,ip⟩ := h
  rw [allTrapSites] at mem
  have small : ∀ k ∈ trapSites, k < 0x2324 := by decide
  rw [ip,offsetSmall i (small i mem)]
  refine ⟨mem,?_⟩
  simp only [trapSites,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem syscallSafety (h : Reach wide q s) (atCall : AtSyscall s) :
    Permitted q (gpr s 0) (gpr s 7) (gpr s 6) (gpr s 2) (gpr s 10) ∧
    gpr s 0 ∈ calls ∧ gpr s 0 ≠ 34 ∧ gpr s 0 ≠ 35 ∧
    DescriptorOK q (gpr s 0) (gpr s 7) (gpr s 6) ∧ (Buffers s → PathDiscipline s) := by
  have p := issue h atCall.location.1
  obtain ⟨mem,tx,rx⟩ := p.numbers
  exact ⟨p,mem,tx,rx,descriptors h.facts.1 p,paths p⟩

theorem Prefix.observe (p : Prefix wide initial q s xs) (atCall : AtSyscall s) :
    Schedule initial (indexOfPc s.RIP :: xs) (following (indexOfPc s.RIP)) := by
  obtain ⟨allowed,h,sub⟩ := p.sound.2
  rw [atCall.location.2] at sub
  exact h.emit (sub List.mem_cons_self)

theorem toolsEffects_refines_workspace
    (p : Prefix wide initial q s xs) (atCall : AtSyscall s) :
    Permitted q (gpr s 0) (gpr s 7) (gpr s 6) (gpr s 2) (gpr s 10) ∧
    gpr s 0 ∈ calls ∧ gpr s 0 ≠ 34 ∧ gpr s 0 ≠ 35 ∧
    DescriptorOK q (gpr s 0) (gpr s 7) (gpr s 6) ∧
    (Buffers s → PathDiscipline s) ∧
    Schedule initial (indexOfPc s.RIP :: xs) (following (indexOfPc s.RIP)) ∧
    (∀ a : Action, initial = [firstSite a.tool] → ∀ c : Choices,
      directCalls a c = Harness.Workspace.invoke a c ∧
      ∃ k, opTrace a c.chunks (indexOfPc s.RIP :: xs) <+:
        (Harness.Workspace.invoke a {chunks := c.chunks, reads := k}).map Attempt.op) ∧
    (∀ choices, setup choices = Harness.Workspace.startup {files := manifest.map Entry.file, setup := choices}) := by
  obtain ⟨args,mem,tx,rx,fds,buf⟩ := syscallSafety p.sound.1 atCall
  have issued := p.observe atCall
  refine ⟨args,mem,tx,rx,fds,buf,issued,?_,install_files⟩
  intro a start c
  rw [start] at issued
  exact ⟨directCalls_exact a c,operationOrder a c.chunks issued⟩

end

section
variable [DataModel σ] [StackModel σ]

end

section
omit [Bindings]

end

section
omit [Bindings]

def required (i : Nat) : List Nat :=
  match i with
  | 0x1c56 => [0x1c43]
  | 0x1c6d | 0x20a3 => [0x1c56,0x1c43]
  | 0x1ff2 | 0x1cc7 => [0x1c6d,0x1c56,0x1c43]
  | 0x1d0e | 0x1cb1 => [0x1cc7,0x1c6d,0x1c56,0x1c43]
  | 0x1d2d => [0x1d0e,0x1cc7,0x1c6d,0x1c56,0x1c43]
  | 0x20b3 => [0x20a3,0x1c56,0x1c43]
  | 0x20df | 0x20cb => [0x20b3,0x20a3,0x1c56,0x1c43]
  | 0x20f0 | 0x2141 => [0x20cb,0x20b3,0x20a3,0x1c56,0x1c43]
  | 0x21b2 => [0x2141,0x20cb,0x20b3,0x20a3,0x1c56,0x1c43]
  | 0x21c1 => [0x21b2,0x2141,0x20cb,0x20b3,0x20a3,0x1c56,0x1c43]
  | 0x21f0 => [0x185c]
  | 0x2209 => [0x21f0,0x185c]
  | 0x2219 => [0x2209,0x21f0,0x185c]
  | 0x2230 => [0x2219,0x2209,0x21f0,0x185c]
  | 0x1944 => [0x1929]
  | 0x1954 => [0x1944,0x1929]
  | 0x1a8a => [0x1a42]
  | 0x1b17 => [0x1a8a,0x1a42]
  | 0x1e07 => [0x1d9a]
  | 0x1dc8 | 0x1ee8 => [0x1e07,0x1d9a]
  | _ => []

private theorem historyStep :
    ∀ i ∈ visible, ∀ j ∈ following i,
      j ∈ visible ∧ (required j).Sublist (i :: required i) := by decide +kernel

theorem history {start xs next : List Nat} (h : Schedule start xs next)
    (initial : ∀ i ∈ start, i ∈ visible ∧ required i = []) :
    ∀ i ∈ next, i ∈ visible ∧ (required i).Sublist xs := by
  induction h with
  | start =>
    intro i hit
    have a := initial i hit
    exact ⟨a.1,by rw [a.2]; exact .slnil⟩
  | @emit xs allowed i _ hit ih =>
    intro j member
    obtain ⟨seen,sub⟩ := ih i hit
    obtain ⟨vis,prior⟩ := historyStep i seen j member
    exact ⟨vis,prior.trans (sub.cons_cons i)⟩

end

section
variable [DataModel σ] [StackModel σ] {wide : 0x100100000 ≤ memoryLimit σ}
  {q : Resources} {xs : List Nat}

theorem Prefix.before {start : List Nat} (h : Prefix wide start q s xs)
    (initial : ∀ i ∈ start, i ∈ visible ∧ required i = [])
    (site : AtSyscall s) : (required (indexOfPc s.RIP)).Sublist xs := by
  obtain ⟨next,sch,sub⟩ := h.sound.2
  rw [site.location.2] at sub
  exact (history sch initial _ (sub List.mem_cons_self)).2

theorem runLifetime (p : Prefix wide [firstSite .run] q s xs) (atCall : AtSyscall s) :
    (s.RIP = pcAt 0x2141 → [0x20cb,0x20b3,0x20a3,0x1c56,0x1c43].Sublist xs) ∧
    (s.RIP = pcAt 0x1d2d → [0x1d0e,0x1cc7,0x1c6d,0x1c56,0x1c43].Sublist xs) ∧
    (s.RIP = pcAt 0x21c1 →
      [0x21b2,0x2141,0x20cb,0x20b3,0x20a3,0x1c56,0x1c43].Sublist xs) := by
  have earlier := p.before (by decide) atCall
  refine ⟨?_,?_,?_⟩ <;> intro ip <;> rw [ip] at earlier <;> exact earlier

end

section
omit [Bindings]

end

end JobChannel.HTTPS.Agent.ToolsEffects
