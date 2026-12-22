import Harness.Proofs.Guarantees.RetainedDecode

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc.Retention
open _root_.JobChannel.Harness _root_.JobChannel.Harness.Tools Provider
open _root_.Harness.Spec.Headline

variable {xs ys zs tail raw key : Bytes} {ts us : Tokens} {n i j : Nat}
    {t : Token} {o : Atom.Output} {f : Parent} {fs : List Parent}

theorem consume_step (read : Provider.next n (ws xs) = some (t,ys)) :
    ProviderHistory.consume n [t] xs = some ys := by
  simp [ProviderHistory.consume,read,guard]

theorem consume_cons {rest : Bytes} (read : ProviderHistory.consume n [t] xs = some ys)
    (next : ProviderHistory.consume n ts ys = some rest) : ProviderHistory.consume n (t::ts) xs = some rest := by
  rw [ProviderHistory.consume] at read ⊢
  obtain ⟨⟨tok,after⟩,eq,ok⟩ := Option.bind_eq_some_iff.mp read
  by_cases same : t = tok
  · simp [guard,same,ProviderHistory.consume] at ok
    subst after
    simpa [eq,guard,same] using next
  · simp [guard,same] at ok
    change (none : Option Bytes) = some ys at ok
    contradiction

theorem consume_append (a : ProviderHistory.consume n ts xs = some ys)
    (b : ProviderHistory.consume n us ys = some zs) : ProviderHistory.consume n (ts ++ us) xs = some zs := by
  induction ts generalizing xs with
  | nil => cases a; exact b
  | cons t ts ih =>
    rw [ProviderHistory.consume] at a
    obtain ⟨⟨tok,after⟩,eq,ok⟩ := Option.bind_eq_some_iff.mp a
    by_cases same : t = tok
    · subst tok
      exact consume_cons (consume_step eq) (ih (by simpa [guard] using ok))
    · simp [guard,same] at ok
      change (none : Option Bytes) = some ys at ok
      contradiction

theorem consume_ws (eq : ws xs = ws ys) (ne : ts ≠ []) :
    ProviderHistory.consume n ts xs = ProviderHistory.consume n ts ys := by
  cases ts with
  | nil => contradiction
  | cons => rw [ProviderHistory.consume,ProviderHistory.consume,eq]

def Scan (n : Nat) (xs : Bytes) (ts : Tokens) (ys : Bytes) : Prop :=
  ∃ rest, ProviderHistory.consume n ts xs = some rest ∧ ws rest = ws ys

theorem Scan.nil (h : ws xs = ws ys) : Scan n xs [] ys := ⟨_,rfl,h⟩

theorem Scan.ofEq (h : ProviderHistory.consume n ts xs = some ys) : Scan n xs ts ys := ⟨_,h,rfl⟩

theorem Scan.append (a : Scan n xs ts ys) (b : Scan n ys us zs) :
    Scan n xs (ts ++ us) zs := by
  obtain ⟨r,ar,eq⟩ := a
  obtain ⟨s,bs,done⟩ := b
  by_cases nil : us = []
  · subst us
    cases bs
    exact ⟨_,by rw [List.append_nil]; exact ar,eq.trans done⟩
  · exact ⟨s,consume_append ar ((consume_ws eq nil).trans bs),done⟩

theorem Scan.finish (a : Scan n xs ts ys) (b : ProviderHistory.consume n [t] ys = some zs) :
    ProviderHistory.consume n (ts ++ [t]) xs = some zs := by
  obtain ⟨r,ar,eq⟩ := a
  exact consume_append ar ((consume_ws eq (by simp : [t] ≠ [])).trans b)

theorem Scan.resume (a : Scan n xs ts ys) (b : ProviderHistory.consume n ts xs = some zs) :
    ws zs = ws ys := by
  obtain ⟨r,ar,eq⟩ := a
  rw [b] at ar
  cases ar
  exact eq

def Boundary (xs : Bytes) : Prop :=
  ∀ b ∈ (ws xs).head?, numberByte b = false

theorem comma (eq : ws xs = 44 :: tail) :
    ProviderHistory.consume n [.comma] xs = some tail ∧ Boundary xs := by
  exact ⟨consume_step (by rw [eq]; rfl),by rw [Boundary,eq]; simp <;> decide⟩

theorem close (eq : ws xs = Close.delimiter i :: tail) :
    ProviderHistory.consume n [closer i] xs = some tail ∧ Boundary xs := by
  constructor
  · apply consume_step
    rw [eq]
    unfold Close.delimiter closer
    split <;> rfl
  · rw [Boundary,eq]
    unfold Close.delimiter
    split <;> simp <;> decide

private theorem quoted (valid : text xs = true) (size : xs.length ≤ n)
    (ok : quoteResult n xs = some (key,tail)) :
    Provider.next n xs = some (.str key,tail) := by
  cases xs with
  | nil => contradiction
  | cons c cs =>
    by_cases eq : c = 34
    · subst c
      rw [providerString (fuel := n) valid (by rw [List.length_cons] at size; omega),ok]
      rfl
    · rw [quoteResult,ite_eq_right eq] at ok
      contradiction

theorem label (pos : Position raw j xs)
    (k : nextKey raw.length xs (f::fs) = some (key,tail)) :
    Scan raw.length xs (labelTokens f.kind key) tail ∧ ws tail = tail := by
  rw [nextKey] at k
  unfold labelTokens
  split at k
  next obj =>
    rw [ite_eq_left obj]
    unfold Member.parse at k
    obtain ⟨⟨name,rest⟩,read,ok⟩ := Option.bind_eq_some_iff.mp k
    dsimp only [guard,Option.bind_eq_bind,Option.bind,Option.pure_def] at ok
    by_cases fresh : (f.kids.map Kid.key).length < 128 ∧ name ∉ f.kids.map Kid.key
    case neg => rw [ite_eq_right fresh] at ok; contradiction
    rw [ite_eq_left fresh] at ok
    dsimp only at ok
    split at ok
    · rename_i after
      cases ok
      obtain ⟨_,_,_,utf⟩ := Atom.padSplit pos.valid
      have first := quoted (n := raw.length) utf
        (Nat.le_trans (ws_len xs) (by have := pos.len; omega)) read
      exact ⟨⟨after,consume_cons (consume_step first) (consume_step rfl),
        (wsTwice after).symm⟩,wsTwice after⟩
    · contradiction
  next arr =>
    rw [ite_eq_right arr]
    cases k
    exact ⟨.nil (wsTwice xs).symm,wsTwice xs⟩

private theorem numberNext {bs : Bytes} (ok : Provider.number bs = true)
    (chars : ∀ b ∈ bs, numberByte b = true) (end_ : ∀ b ∈ tail.head?, numberByte b = false) :
    Provider.next n (bs ++ tail) = some (.num bs,tail) := by
  obtain ⟨take,drop⟩ := digitsAppend chars end_
  cases bs with
  | nil => contradiction
  | cons c cs =>
    have h := chars c (by simp)
    rw [List.cons_append] at take drop ⊢
    rw [Provider.next]
    · simp only [take,drop,ok,ite_true]
    all_goals
      intro _ eq
      rw [(List.cons.inj eq).1] at h
      contradiction

private theorem numberStop (end_ : Boundary xs) : ∀ b ∈ xs.head?, numberByte b = false := by
  cases xs with
  | nil => simp
  | cons b bs =>
    by_cases test : whitespace b = true
    · have ok := (show ∀ u : UInt8, whitespace u = true → numberByte u = false
        by decide +kernel) b test
      simpa using ok
    · simpa [Boundary,ws,test] using end_

structure Parsed (n : Nat) (xs : Bytes) (o : Atom.Output) : Prop where
  value : Boundary o.rest → Scan n xs o.value.render o.rest
  obj : o.kind = 1 → ProviderHistory.consume n o.value.render xs = some o.rest

private theorem container (clean : ws xs = xs)
    (eq : xs = 123 :: tail ∧ i = 1 ∨ xs = 91 :: tail ∧ i = 2)
    (no : (Atom.container i tail).descend = false) :
    Parsed n xs (Atom.container i tail) := by
  have start : ProviderHistory.consume n [Atom.opener i] xs = some tail := by
    apply consume_step
    rw [clean]
    rcases eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl
  dsimp only [Atom.container] at no ⊢
  split at no
  next h =>
    rw [ite_eq_left h]
    have stop : ws tail = Close.delimiter i :: (ws tail).tail := by
      cases rest : ws tail with
      | nil => rw [rest] at h; contradiction
      | cons b bs => rw [rest,List.head?_cons] at h; rw [Option.some.inj h]; rfl
    have done := consume_append start (close stop).1
    rcases eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · constructor
      · intro _
        apply Scan.ofEq
        change ProviderHistory.consume n (Value.obj []).render _ = _
        rw [Value.render]; exact done
      · intro _
        change ProviderHistory.consume n (Value.obj []).render _ = _
        rw [Value.render]; exact done
    · constructor
      · intro _
        apply Scan.ofEq
        change ProviderHistory.consume n (Value.arr []).render _ = _
        rw [Value.render]; exact done
      · intro bad; exact ((by decide : (2 : Nat) ≠ 1) bad).elim
  next => contradiction

theorem leaf (valid : text xs = true) (size : xs.length ≤ n) (clean : ws xs = xs)
    (read : Atom.parse n xs = some o) (no : o.descend = false) : Parsed n xs o := by
  cases xs with
  | nil => contradiction
  | cons b bs =>
    rw [Atom.parse] at read
    split at read
    · obtain ⟨⟨v,r⟩,q,rfl⟩ := Option.map_eq_some_iff.mp read
      constructor
      · intro _
        apply Scan.ofEq
        change ProviderHistory.consume n (Value.str v).render _ = _
        rw [Value.render]
        exact consume_step (by rw [clean]; exact quoted valid size q)
      · intro bad; exact ((by decide : (3 : Nat) ≠ 1) bad).elim
    split at read
    · subst b
      cases read
      exact container clean (.inr ⟨rfl,rfl⟩) no
    split at read
    · subst b
      cases read
      exact container clean (.inl ⟨rfl,rfl⟩) no
    split at read
    · rename_i test
      obtain ⟨r,h,rfl⟩ := Option.map_eq_some_iff.mp read
      have eq := Atom.spell h
      constructor
      · intro _
        refine ⟨r,?_,(wsTwice r).symm⟩
        change ProviderHistory.consume n (Atom.literalValue b).render (b::bs) = _
        rw [eq]
        rcases test with rfl|rfl|rfl
        · change ProviderHistory.consume n (Value.flag false).render (Atom.wordBytes 102 ++ r) = some r
          rw [Value.render]
          apply consume_step
          rfl
        · change ProviderHistory.consume n Value.null.render (Atom.wordBytes 110 ++ r) = some r
          rw [Value.render]
          apply consume_step
          rfl
        · change ProviderHistory.consume n (Value.flag true).render (Atom.wordBytes 116 ++ r) = some r
          rw [Value.render]
          apply consume_step
          rfl
      · intro bad
        have ne : Atom.wordTag b ≠ 1 := by rcases test with rfl|rfl|rfl <;> decide
        exact (ne bad).elim
    · obtain ⟨⟨kind,count⟩,h,rfl⟩ := Option.map_eq_some_iff.mp read
      obtain ⟨k,_,_,ok,chars⟩ := Number.sound h
      constructor
      · intro end_
        let rest := (b::bs).drop count
        have stop : Boundary rest := by simpa only [Boundary,wsTwice] using
          (show Boundary (ws rest) from end_)
        refine ⟨rest,?_,(wsTwice rest).symm⟩
        change ProviderHistory.consume n (Value.num ((b::bs).take count)).render (b::bs) = _
        rw [Value.render]
        apply consume_step
        rw [clean]
        have eq := numberNext (n := n) ok chars (numberStop stop)
        rw [show (b::bs).take count ++ rest = b::bs from List.take_append_drop ..] at eq
        exact eq
      · intro bad
        change kind = 1 at bad
        omega

theorem descend (read : Atom.parse n xs = some o)
    (yes : o.descend = true) :
    ∃ body, ProviderHistory.consume n [Atom.opener o.kind] xs = some body ∧ ws body = ws o.rest := by
  cases xs with
  | nil => contradiction
  | cons b bs =>
    rw [Atom.parse] at read
    split at read
    · obtain ⟨⟨_,_⟩,_,rfl⟩ := Option.map_eq_some_iff.mp read; contradiction
    split at read
    · subst b
      cases read
      dsimp only [Atom.container] at yes ⊢
      split at yes
      · contradiction
      next more => rw [ite_eq_right more]; exact ⟨bs,consume_step rfl,(wsTwice bs).symm⟩
    split at read
    · subst b
      cases read
      dsimp only [Atom.container] at yes ⊢
      split at yes
      · contradiction
      next more => rw [ite_eq_right more]; exact ⟨bs,consume_step rfl,(wsTwice bs).symm⟩
    split at read
    · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp read; contradiction
    · obtain ⟨⟨_,_⟩,_,rfl⟩ := Option.map_eq_some_iff.mp read; contradiction

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc.Retention

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc.Retention
open _root_.JobChannel.Harness _root_.JobChannel.Harness.Tools Provider
open _root_.Harness.Spec.Headline

variable {raw xs ys zs tail : Bytes} {ks ls : List Kid} {kind : Nat} {r : Kid}
    {endAt : Option Bytes} {f : Parent} {fs : List Parent} {book : Archive} {node : Node}

structure Child (raw : Bytes) (kind : Nat) (xs : Bytes) (r : Kid) : Prop where
  name : Scan raw.length xs (labelTokens kind r.key) (raw.drop r.start)
  clean : ws (raw.drop r.start) = raw.drop r.start
  bound : r.stop ≤ raw.length
  run : Scan raw.length (raw.drop r.start) r.value.render (raw.drop r.stop)
  obj : r.kind = 1 → ProviderHistory.consume raw.length r.value.render (raw.drop r.start) =
    some (raw.drop r.stop)

inductive Rows (raw : Bytes) (kind : Nat) : Bytes → List Kid → Option Bytes → Prop where
  | nil {xs ys : Bytes} (space : ws xs = ws ys) : Rows raw kind xs [] (some ys)
  | last {xs : Bytes} {r : Kid} (child : Child raw kind xs r) : Rows raw kind xs [r] none
  | more {xs : Bytes} {r : Kid} {rest : Bytes} {ks : List Kid} {done : Option Bytes}
      (child : Child raw kind xs r)
      (sep : ProviderHistory.consume raw.length [.comma] (raw.drop r.stop) = some rest)
      (later : Rows raw kind rest ks done) : Rows raw kind xs (r :: ks) done

theorem Rows.extend (p : Rows raw kind xs ks (some ys))
    (last : ∀ pre, ws pre = ws ys → Rows raw kind pre ls endAt) :
    Rows raw kind xs (ks ++ ls) endAt := by
  generalize eq : some ys = stop at p
  induction p with
  | nil space => cases eq; exact last _ space
  | last => contradiction
  | more child sep _ ih => exact .more child sep (ih eq)

theorem Rows.scan (p : Rows raw kind xs ks (some ys)) :
    Scan raw.length xs (ks.flatMap (fun k => childTokens kind k ++ [.comma])) ys := by
  generalize eq : some ys = stop at p
  induction p with
  | nil space => cases eq; exact .nil space
  | last => contradiction
  | more child sep _ ih =>
    rw [List.flatMap_cons]
    exact (Scan.ofEq ((child.name.append child.run).finish sep)).append (ih eq)

def Inside (raw : Bytes) (f : Parent) (stop : Option Bytes) : Prop :=
  ∃ body, ProviderHistory.consume raw.length [Atom.opener f.kind] (raw.drop f.start) = some body ∧
    Rows raw f.kind body f.kids stop

def Layout (raw : Bytes) (node : Node) : Prop :=
  node.kids ≠ [] → ∃ body,
    ProviderHistory.consume raw.length [Atom.opener node.kind] (raw.drop node.start) = some body ∧
    Rows raw node.kind body node.kids none

def Layouts (raw : Bytes) (book : Archive) : Prop :=
  ∀ i, Layout raw (book i)

theorem Layouts.record (h : Layouts raw book) (good : Layout raw node) :
    Layouts raw (book.record node) := by
  intro i
  rw [Archive.record]
  split
  · exact good
  · exact h i

theorem Inside.scan (p : Inside raw f (some ys)) :
    Scan raw.length (raw.drop f.start) (prefixTokens f.kind f.kids) ys := by
  obtain ⟨_,read,rows⟩ := p
  exact (Scan.ofEq read).append rows.scan

theorem Child.change (p : Child raw kind xs r) (w : ws ys = ws xs) :
    Child raw kind ys r :=
  ⟨(Scan.nil w).append p.name,p.clean,p.bound,p.run,p.obj⟩

theorem Inside.more (p : Inside raw f (some xs)) (child : Child raw f.kind xs r)
    (sep : ProviderHistory.consume raw.length [.comma] (raw.drop r.stop) = some tail) :
    Inside raw {f with kids := f.kids ++ [r]} (some tail) := by
  obtain ⟨body,read,rows⟩ := p
  exact ⟨body,read,rows.extend fun _ w => .more (child.change w) sep (.nil rfl)⟩

private theorem joinLast (g : Kid → Tokens) (children : List Kid) (last : Kid) :
    Provider.join ((children ++ [last]).map g) =
      children.flatMap (fun k => g k ++ [.comma]) ++ g last := by
  induction children with
  | nil => simp [Provider.join]
  | cons k ks ih =>
    have eq : Provider.join (g k :: (ks ++ [last]).map g) =
        g k ++ .comma :: Provider.join ((ks ++ [last]).map g) := by
      cases ks <;> simp [Provider.join]
    rw [List.cons_append,List.map_cons,eq,ih,List.flatMap_cons]
    simp only [List.append_assoc,List.cons_append,List.nil_append]

private theorem finishTokens (kind : Nat) (ks : List Kid) (r : Kid) :
    (containerValue kind (ks ++ [r])).render =
      prefixTokens kind ks ++ childTokens kind r ++ [closer kind] := by
  by_cases one : kind = 1
  · rw [containerValue,ite_eq_left one,objectValue,Value.render,List.map_map,joinLast]
    simp only [prefixTokens,Atom.opener,childTokens,labelTokens,closer,one,ite_true,
      Function.comp_apply,List.cons_append,List.nil_append,List.append_assoc]
  · rw [containerValue,ite_eq_right one,Value.render,List.map_map,joinLast]
    simp only [prefixTokens,Atom.opener,childTokens,labelTokens,closer,one,ite_false,
      Function.comp_apply,List.cons_append,List.nil_append,List.append_assoc]

theorem Inside.done (p : Inside raw f (some xs)) (child : Child raw f.kind xs r)
    (sep : ProviderHistory.consume raw.length [closer f.kind] (raw.drop r.stop) = some tail) (j : Nat) :
    Layout raw (f.close r j) ∧
    ProviderHistory.consume raw.length (f.close r j).value.render (raw.drop f.start) = some tail := by
  constructor
  · intro _
    obtain ⟨body,read,rows⟩ := p
    exact ⟨body,read,rows.extend fun _ w => .last (child.change w)⟩
  · change ProviderHistory.consume _ (containerValue f.kind (f.kids ++ [r])).render _ = _
    rw [finishTokens]
    exact (p.scan.append (child.name.append child.run)).finish sep

def Stack (raw : Bytes) (start : Nat) (key : Bytes) : List Parent → Prop
  | [] => ws raw = raw.drop start
  | f :: fs => ∃ xs, Inside raw f (some xs) ∧
    Scan raw.length xs (labelTokens f.kind key) (raw.drop start) ∧
    ws (raw.drop f.start) = raw.drop f.start ∧ Stack raw f.start f.key fs

def Ready (raw : Bytes) (xs : Bytes) : List Parent → Prop
  | [] => xs = raw
  | f :: fs => Inside raw f (some xs) ∧
    ws (raw.drop f.start) = raw.drop f.start ∧ Stack raw f.start f.key fs

theorem Ready.prepare {key : Bytes} {j : Nat} (h : Ready raw xs fs)
    (pos : Position raw j xs) (hit : nextKey raw.length xs fs = some (key,tail))
    (post : Position raw (raw.length-tail.length) tail) :
    Stack raw (raw.length-tail.length) key fs ∧ ws tail = tail := by
  cases fs with
  | nil =>
    rw [nextKey] at hit
    cases hit
    rw [Stack,post.suffix]
    rw [Ready] at h
    subst xs
    exact ⟨rfl,wsTwice _⟩
  | cons f fs =>
    rw [Ready] at h
    obtain ⟨inside,clean,up⟩ := h
    obtain ⟨scan,trim⟩ := label pos hit
    rw [Stack,post.suffix]
    exact ⟨⟨xs,inside,scan,clean,up⟩,trim⟩

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc.Retention

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc.Retention
open _root_.JobChannel.Harness _root_.JobChannel.Harness.Tools Provider
open _root_.Harness.Spec.Headline

variable {raw xs ys key : Bytes} {i j : Nat} {r : Kid} {f : Parent} {fs : List Parent}
    {book : Archive} {again : Resume} {o : Atom.Output}

structure Finished (raw : Bytes) (book : Archive) (i : Nat)
    (fs : List Parent) (r : Kid) (xs : Bytes) : Prop extends Pure.ClosedRow raw book i fs r xs where
  layouts : Layouts raw book
  stack : Stack raw r.start r.key fs
  clean : ws (raw.drop r.start) = raw.drop r.start
  read : Boundary xs → Scan raw.length (raw.drop r.start) r.value.render xs
  exactObj : r.kind = 1 → ProviderHistory.consume raw.length r.value.render (raw.drop r.start) = some xs

def Valid (raw : Bytes) : Plan → Prop
  | none => True
  | some (book,limit) => Pure.ArchiveValid raw book limit ∧ Layouts raw book ∧
      ws raw = raw.drop (book 1).start

def Continue (raw : Bytes) (i : Nat) (again : Resume) : Prop :=
  ∀ {j : Nat} {book : Archive} {fs : List Parent} {xs : Bytes}, fs.length < 64 → Position raw j xs →
    Pure.Due raw book i j fs → Layouts raw book → Ready raw xs fs →
    Valid raw (again book i fs xs)

theorem Finished.child (p : Finished raw book i (f::fs) r xs)
    (edge : Boundary xs) (name : Scan raw.length ys (labelTokens f.kind r.key) (raw.drop r.start)) :
    Child raw f.kind ys r := by
  refine ⟨name,p.clean,Nat.le.intro p.pos.len,?_,?_⟩
  · rw [p.pos.suffix]; exact p.read edge
  · rw [p.pos.suffix]; exact p.exactObj

theorem Finished.ascendValid (p : Finished raw book i fs r xs)
    (depth : fs.length < 64) (resume : Continue raw (i+1) again) :
    Valid raw (ascend again i fs book r xs) := by
  induction fs generalizing book r xs with
  | nil =>
    rw [ascend]
    split
    next done =>
      have first := p.up
      rw [Pure.Prepared] at first
      have row := p.row
      rw [first.1] at row
      refine ⟨p.toClosedRow.root done,p.layouts,?_⟩
      change ws raw = raw.drop (book 1).toKid.start
      rw [row]
      exact p.stack
    next => exact True.intro
  | cons f fs ih =>
    rw [List.length_cons] at depth
    have stack := p.stack
    rw [Stack] at stack
    obtain ⟨ys,inside,name,clean,up⟩ := stack
    rw [ascend]
    cases eq : ws xs with
    | nil => exact True.intro
    | cons b tail =>
      dsimp only
      split
      next more =>
        rw [more.1] at eq
        have wait := p.up
        rw [Pure.Prepared] at wait
        obtain ⟨g,prior,parent⟩ := wait
        have progress : r.stop < skip r.stop xs+1 := by have := ws_len xs; unfold skip; omega
        have attached := g.add p.tree p.row p.step p.lt progress
        rw [p.next] at attached
        have family := prior.more (child := r) g.kind p.leaf p.lt p.pos eq
        have child := p.child (comma (n := raw.length) eq).2 name
        have path := inside.more child (tail := tail) (by rw [p.pos.suffix]; exact (comma eq).1)
        exact resume depth (p.pos.punct eq (by decide) (by decide))
          ⟨attached,family,parent⟩ p.layouts ⟨path,clean,up⟩
      next =>
        split
        next delim =>
          rw [delim] at eq
          have child := p.child (close (n := raw.length) eq).2 name
          obtain ⟨layout,read⟩ := inside.done child (tail := tail)
            (by rw [p.pos.suffix]; exact (close eq).1) (skip r.stop xs+1)
          exact ih ⟨p.toClosedRow.close depth eq,p.layouts.record layout,up,clean,
            fun _ => .ofEq read,fun _ => read⟩ (by omega)
        next => exact True.intro

theorem installValid (resume : Continue raw (i+1) again)
    (depth : fs.length < 64) (pos : Position raw j xs)
    (wait : Pure.Prepared raw book i j key fs) (layouts : Layouts raw book)
    (stack : Stack raw j key fs) (clean : ws xs = xs)
    (read : Atom.parse raw.length xs = some o) :
    Valid raw (install again book i raw.length j fs key o) := by
  have ok := Atom.sound pos.valid (by have := pos.len; omega) read
  have post := (pos.atom ok).1
  have trim : ws (raw.drop j) = raw.drop j := by rw [pos.suffix,clean]
  unfold install
  split
  next yes =>
    split
    next room =>
      obtain ⟨body,head,pad⟩ := descend read yes
      refine resume room.1 post ?_ layouts ?_
      · rw [Pure.Due]
        exact ⟨⟨Nat.lt_succ_self _,(ok.openCase yes).1,.empty,.nil,by simp,by simp⟩,
          Family.init pos ok yes,wait⟩
      · rw [Ready]
        refine ⟨⟨body,?_,.nil pad⟩,trim,stack⟩
        change ProviderHistory.consume _ [Atom.opener o.kind] (raw.drop j) = _
        rw [pos.suffix]; exact head
    next => exact True.intro
  next no =>
    have no := Bool.eq_false_iff.mpr no
    obtain ⟨shape,leafOk⟩ := ok.node pos no i key depth
    have row := Pure.publishRow (fs := fs) (node := o.node raw.length i j key) (i := i)
      rfl post wait shape leafOk (by simp [Atom.Output.node]) .empty
    have atom := leaf pos.valid (by have := pos.len; omega) clean read no
    have done : Finished raw (book.record (o.node raw.length i j key)) i fs
        (o.node raw.length i j key).toKid o.rest := by
      refine ⟨row,layouts.record (fun ne => (ne rfl).elim),stack,trim,?_,?_⟩
      · change Boundary o.rest → Scan _ (raw.drop j) o.value.render o.rest
        rw [pos.suffix]; exact atom.value
      · change o.kind = 1 → ProviderHistory.consume _ o.value.render (raw.drop j) = _
        rw [pos.suffix]; exact atom.obj
    exact done.ascendValid depth resume

theorem loopValid (raw : Bytes) (i fuel : Nat) : Continue raw i (loop raw.length fuel) := by
  induction fuel generalizing i with
  | zero =>
    intro j book fs xs _ _ _ _ _
    exact True.intro
  | succ fuel ih =>
    intro j book fs xs depth pos due layouts ready
    rw [loop]
    dsimp only
    cases eq : nextKey raw.length xs fs with
    | none => exact True.intro
    | some pair =>
      obtain ⟨key,tail⟩ := pair
      obtain ⟨here,wait⟩ := due.ready pos eq
      obtain ⟨stack,clean⟩ := ready.prepare pos eq here
      dsimp only
      cases read : Atom.parse raw.length tail with
      | none => exact True.intro
      | some o => exact installValid (ih (i+1)) depth here wait layouts stack clean read

theorem planValid (valid : text raw = true) : Valid raw (plan raw) :=
  loopValid raw 1 65536 (fs := []) (book := emptyBook) (j := 0)
    (by decide) ⟨Nat.zero_add _,rfl,valid⟩ ⟨rfl,rfl⟩ (fun _ ne => (ne rfl).elim) rfl

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc.Retention

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc.Retention
open _root_.JobChannel.Harness _root_.JobChannel.Harness.Tools Provider
open _root_.Harness.Spec.Headline

variable {raw xs body : Bytes} {ks : List Kid} {r : Kid}
    {book : Archive} {i a stop limit : Nat} {out : List Item}

private def members (ks : List Kid) : Provider.Members := ks.map fun k => (k.key,k.value)

private theorem startHere (h : Child raw 1 xs r) (name : r.key = literal "output")
    (opener : ProviderHistory.consume raw.length [.leftArr] (raw.drop r.start) = some body) (ks : List Kid) :
    Provider.get (members (r::ks)) "output" = some r.value ∧
    ProviderHistory.outputStart raw.length (members (r::ks)) xs = some body := by
  obtain ⟨rest,label,w⟩ := h.name
  change ProviderHistory.consume _ [.str r.key,.colon] _ = _ at label
  have start := (consume_ws (n := raw.length) w (by simp : [Token.leftArr] ≠ [])).trans opener
  constructor
  · simp [Provider.get,members,name]
  · change ProviderHistory.outputStart _ ((r.key,r.value)::members ks) _ = _
    rw [ProviderHistory.outputStart]
    simp only [label,Option.bind_eq_bind,Option.bind,ite_eq_left name,start]

private theorem seek (rows : Rows raw 1 xs ks none) (unique : (ks.map Kid.key).Nodup)
    (mem : r ∈ ks) (name : r.key = literal "output")
    (opener : ProviderHistory.consume raw.length [.leftArr] (raw.drop r.start) = some body) :
    Provider.get (members ks) "output" = some r.value ∧
    ProviderHistory.outputStart raw.length (members ks) xs = some body := by
  generalize eq : (none : Option Bytes) = done at rows
  induction rows with
  | nil => contradiction
  | last child =>
    cases List.mem_singleton.mp mem
    exact startHere child name opener []
  | @more xs k rest ks done child sep _ ih =>
    rw [List.map_cons,List.nodup_cons] at unique
    rcases List.mem_cons.mp mem with rfl | later
    · exact startHere child name opener ks
    have ne : k.key ≠ literal "output" :=
      fun e => unique.1 (List.mem_map.mpr ⟨r,later,name.trans e.symm⟩)
    obtain ⟨selected,tail⟩ := ih unique.2 later eq
    obtain ⟨after,label,w⟩ := child.name
    change ProviderHistory.consume _ [.str k.key,.colon] _ = _ at label
    have skip : ProviderHistory.consume raw.length (k.value.render ++ [.comma]) after = some rest :=
      (consume_ws w (by simp : k.value.render ++ [Token.comma] ≠ [])).trans
        (child.run.finish sep)
    constructor
    · change ((k.key,k.value)::members ks).lookup (literal "output") = _
      rw [List.lookup_cons,show (literal "output" == k.key) = false from
        beq_eq_false_iff_ne.mpr (Ne.symm ne)]
      exact selected
    · change ProviderHistory.outputStart _ ((k.key,k.value)::members ks) _ = _
      rw [ProviderHistory.outputStart]
      simp only [label,Option.bind_eq_bind,Option.bind,ite_eq_right ne,skip,tail]

private theorem piece (h : Child raw 2 xs r) (kind : r.kind = 1) :
    ProviderHistory.consume raw.length r.value.render (ws xs) = some (raw.drop r.stop) ∧
    (ws xs).take ((ws xs).length - (raw.drop r.stop).length) = r.chunk raw := by
  have equal : ws xs = raw.drop r.start := by
    have label := h.name
    change Scan _ xs [] (raw.drop r.start) at label
    exact (label.resume (zs := xs) rfl).trans h.clean
  rw [equal]
  refine ⟨h.obj kind,?_⟩
  rw [Kid.chunk,slice,List.length_drop,List.length_drop]
  have := h.bound
  congr 1
  omega

private theorem cutSlices (rows : Rows raw 2 xs ks none)
    (obj : ∀ k ∈ ks, k.kind = 1) :
    ProviderHistory.slices raw.length (ks.map Kid.value) xs = some (ks.map fun k => k.chunk raw) := by
  generalize eq : (none : Option Bytes) = done at rows
  induction rows with
  | nil => contradiction
  | last child =>
    obtain ⟨read,part⟩ := piece child (obj _ (.head _))
    simp only [List.map_cons,List.map_nil,ProviderHistory.slices,read,Option.bind_eq_bind,Option.bind,
      Option.pure_def,part]
  | @more xs k rest ks done child sep _ ih =>
    obtain ⟨read,part⟩ := piece child (obj _ (.head _))
    have tail := ih (fun k mem => obj k (.tail _ mem)) eq
    cases ks with
    | nil =>
      simp only [List.map_cons,List.map_nil,ProviderHistory.slices,read,Option.bind_eq_bind,Option.bind,
        Option.pure_def,part]
    | cons k' ks =>
      rw [List.map_cons] at tail
      rw [List.map_cons,List.map_cons,ProviderHistory.slices]
      simp only [read,Option.bind_eq_bind,Option.bind,Option.pure_def,part,sep,tail,List.map_cons]

private theorem fragmentEq (chunks : List Bytes) :
    List.intercalate [44] chunks = fragment true chunks := by
  induction chunks with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => simp [fragment]
    | cons y ys =>
      rw [List.intercalate_cons_cons,ih]
      simp [fragment,List.append_assoc]

private theorem emptyRange (ord : Ordered i stop a []) : i = stop := by
  cases ord
  rfl

private theorem kinds (h : Pure.ArchiveValid raw book limit)
    (ord : Ordered i stop a ks) (good : ∀ k ∈ ks, ChildAt book limit k) :
    i ≤ stop ∧ (i = stop → ks = []) ∧
    (∀ fuel seen items, Projection.loop (book.table limit) stop fuel i seen items = some out →
      ∀ k ∈ ks, k.kind = 1) := by
  induction ord with
  | nil => exact ⟨Nat.le_refl _,fun _ => rfl,by simp⟩
  | @cons i n a r rs idx _ _ ih =>
    subst i
    have p := good r (.head _)
    obtain ⟨le,empty,objects⟩ := ih (fun k mem => good k (.tail _ mem))
    have inc := (h.shape _ p.pos p.live).advance
    rw [p.same] at inc
    refine ⟨by omega,by omega,?_⟩
    intro fuel seen items run k mem
    cases fuel with
    | zero => rw [Projection.loop] at run; contradiction
    | succ fuel =>
      rw [Projection.loop] at run
      obtain ⟨⟨seen',items'⟩,item,last⟩ := Option.bind_eq_some_iff.mp run
      rcases List.mem_cons.mp mem with rfl | later
      · unfold Projection.item at item
        obtain ⟨_,fields,_⟩ := Option.bind_eq_some_iff.mp item
        unfold Table.fields Fields.unpack at fields
        split at fields
        · rename_i obj
          rw [Archive.row p.pos] at obj
          exact (congrArg Kid.kind p.same).symm.trans obj
        · contradiction
      · dsimp only at last
        rw [p.next] at last
        by_cases more : r.next < n
        · rw [ite_eq_left more] at last
          exact objects fuel seen' items' last k later
        · rw [empty (by omega)] at later
          contradiction

private theorem selected (h : Pure.ArchiveValid raw book limit)
    {seen : List Bytes}
    (ok : Projection.output (book.table limit) (Controller.owner .primeCounting).model = some (i,seen)) :
    (book 1).kind = 1 ∧ (book i).kind = 2 ∧
    ∃ r ∈ (book 1).kids, r.key = literal "output" ∧ r.index = i := by
  unfold Projection.output at ok
  obtain ⟨idx,parsed,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,ok⟩ := Projection.guarded ok
  obtain ⟨_,ok⟩ := Projection.guarded ok
  obtain ⟨array,ok⟩ := Projection.guarded ok
  obtain ⟨_,ok⟩ := Projection.guarded ok
  obtain ⟨_,ok⟩ := Projection.guarded ok
  obtain ⟨_,ok⟩ := Projection.guarded ok
  obtain ⟨ids,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,ok⟩ := Projection.guarded ok
  obtain ⟨_,ok⟩ := Projection.guarded ok
  obtain ⟨_,ok⟩ := Projection.guarded ok
  change some (idx.get 1,ids) = some (i,seen) at ok
  have indexEq : idx.get 1 = i := congrArg Prod.fst (Option.some.inj ok)
  subst i
  have pos : 0 < idx.get 1 := by
    by_cases bad : idx.get 1 = 0
    · rw [bad] at array
      exact ((by decide : (0 : Nat) ≠ 2) array).elim
    · omega
  rw [Archive.row pos] at array
  unfold Table.fields Fields.unpack at parsed
  rw [Archive.row Nat.zero_lt_one] at parsed
  split at parsed
  · rename_i obj
    have unique : (((book 1).kids.map book.member).map Fields.Member.name).Nodup := by
      rw [List.map_map]
      exact ((h.shape 1 Nat.zero_lt_one h.lower).obj obj).2.1
    refine ⟨obj,array,?_⟩
    by_cases present : Fields.key 1 ∈ ((book 1).kids.map book.member).map Fields.Member.name
    · obtain ⟨m,mem,name⟩ := List.mem_map.mp present
      have found := Projection.foundField parsed unique (by decide : 1 < 20)
        (by decide) mem name
      obtain ⟨r,atRow,rfl⟩ := List.mem_map.mp mem
      exact ⟨r,atRow,name,found.symm⟩
    · have absent := Projection.unchangedField parsed (by decide : 1 < 20)
        (by decide) present
      rw [absent] at pos
      exact (Nat.lt_irrefl 0 pos).elim
  · contradiction

theorem retainedOutput (h : Pure.ArchiveValid raw book limit) (layouts : Layouts raw book)
    (start : ws raw = raw.drop (book 1).start)
    (ok : Projection.project (book.table limit) (Controller.owner .primeCounting).model = some (i,out)) :
    ProviderHistory.retained raw = some (fragment true (book.chunks raw i)) := by
  unfold Projection.project at ok
  obtain ⟨⟨a,seen⟩,outer,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨nonempty,ok⟩ := Projection.guarded ok
  obtain ⟨items,run,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,ok⟩ := Projection.guarded ok
  change some (a,items) = some (i,out) at ok
  have indexEq : a = i := congrArg Prod.fst (Option.some.inj ok)
  subst i
  obtain ⟨root,arr,r,mem,name,index⟩ := selected h outer
  obtain ⟨lo,hi,same⟩ := h.kids 1 Nat.zero_lt_one h.lower r mem
  rw [index] at lo hi same
  have pos := Nat.lt_trans Nat.zero_lt_one lo
  have live := Nat.lt_of_lt_of_le hi (h.below 1 Nat.zero_lt_one h.lower)
  have shape := h.shape a pos live
  have order := shape.ordered
  rw [h.index a pos live] at order
  rw [Archive.row pos] at nonempty run
  have populated : (book a).kids ≠ [] := by
    intro nil
    rw [nil] at order
    exact (Nat.ne_of_lt nonempty) (emptyRange order)
  have objects := (kinds (out := items) h order (by
    intro k hk
    obtain ⟨l,u,row⟩ := h.kids a pos live k hk
    exact ⟨Nat.lt_trans pos l,Nat.lt_of_lt_of_le u (h.below a pos live),row⟩)).2.2
      128 seen [] run
  obtain ⟨itemsStart,arrayOpen,arrayRows⟩ := layouts a populated
  rw [arr] at arrayOpen arrayRows
  obtain ⟨body,rootOpen,rootRows⟩ := layouts 1 (by intro nil; rw [nil] at mem; contradiction)
  rw [root] at rootOpen rootRows
  have enter : ProviderHistory.consume raw.length [.leftObj] raw = some body := by
    have trim : ws raw = ws (raw.drop (book 1).start) := by rw [← start,wsTwice]
    exact (consume_ws trim (by simp : [Token.leftObj] ≠ [])).trans rootOpen
  obtain ⟨value,unique,_⟩ := (h.shape 1 Nat.zero_lt_one h.lower).obj root
  have parsed : Provider.document raw = some (.obj (members (book 1).kids)) :=
    h.parsed.trans (congrArg some value)
  have openArray : ProviderHistory.consume raw.length [.leftArr] (raw.drop r.start) = some itemsStart := by
    rw [← same]
    exact arrayOpen
  obtain ⟨lookup,found⟩ := seek rootRows unique mem name openArray
  have array : Provider.array (members (book 1).kids) "output" =
      some ((book a).kids.map Kid.value) := by
    rw [Provider.array,lookup,← same]
    change (match some (book a).value with | some (.arr vs) => some vs | _ => none) = _
    rw [shape.arr arr]
  have sliced := cutSlices arrayRows objects
  unfold ProviderHistory.retained
  simp only [parsed,Option.bind_eq_bind,Option.bind,array,enter,found,sliced,Option.pure_def,
    fragmentEq,Archive.chunks]

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc.Retention

namespace Harness.Proofs.ServiceObservable
open JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc.Retention

theorem retained : Retained := by
  intro raw
  unfold Decode.fn Decode.candidate
  split
  next valid =>
    have good := planValid valid.2
    cases eq : Decode.Doc.plan raw with
    | none => exact fun ne => (ne rfl).elim
    | some pair =>
      obtain ⟨book,limit⟩ := pair
      rw [eq,Valid] at good
      change (Decode.Doc.output raw book limit).1 ≠ [] →
        Harness.Spec.Headline.ProviderHistory.retained raw = some (Decode.Doc.output raw book limit).2
      unfold Decode.Doc.output
      cases proj : Decode.Projection.project (book.table limit)
          (JobChannel.Controller.owner .primeCounting).model with
      | none => exact fun ne => (ne rfl).elim
      | some pair =>
        obtain ⟨i,items⟩ := pair
        exact fun _ => retainedOutput good.1 good.2.1 good.2.2 proj
  next => exact fun ne => (ne rfl).elim

end Harness.Proofs.ServiceObservable
